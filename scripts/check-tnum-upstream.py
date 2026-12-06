#!/usr/bin/env python3
"""Report Linux tnum changes and compare its symbols with the Rocq model."""

import argparse
from pathlib import Path
import re
import sys
from urllib.error import HTTPError
from urllib.request import Request, urlopen


LINUX_REPOSITORY = "https://github.com/torvalds/linux"
LINUX_RAW = "https://raw.githubusercontent.com/torvalds/linux"
LINUX_HEAD = "https://api.github.com/repos/torvalds/linux/commits/master"
LINUX_BASELINE = "4f069ab1ec243e6b60dc438772905855c60774e8"
TNUM_FILES = ("kernel/bpf/tnum.c", "include/linux/tnum.h")
TNUM_LOG_FILE = "kernel/bpf/log.c"
ROCQ_MODEL = Path(__file__).resolve().parents[1] / "tnum" / "tnum.v"

# The Rocq byte swap takes the width as an argument.
LINUX_TO_ROCQ = {
    "tnum_bswap16": "tnum_bswap",
    "tnum_bswap32": "tnum_bswap",
    "tnum_bswap64": "tnum_bswap",
}

C_COMMENTS_AND_STRINGS = re.compile(
    r"""/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""",
    re.DOTALL,
)
C_DECLARATION = re.compile(
    r"^(?!return\b)(?:[A-Za-z_]\w*[ \t*]+)*[A-Za-z_]\w*"
    r"(?:[ \t*]+|[ \t*]*\n[ \t]*)(tnum_\w+)\s*(?:\(|[=;])"
    r"|^[ \t]*#[ \t]*define[ \t]+(tnum_\w+)\(",
    re.MULTILINE,
)
C_TOKEN = re.compile(
    C_COMMENTS_AND_STRINGS.pattern
    + r"|[A-Za-z_]\w*|(?:\.\d|\d)(?:[eEpP][+-]|[\w.])*"
    + r"|<<=|>>=|\.\.\.|##|->|\+\+|--|&&|\|\||<<|>>|[+\-*/%&|^!=<>]=|\S",
    re.DOTALL,
)
C_DECLARATOR_DELIMITER = re.compile(r"[();{]")
C_BRACE = re.compile(r"[{}]")
ROCQ_TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"]|"")*"|[^"(*]+|.', re.DOTALL)
ROCQ_DECLARATION = re.compile(r"\b(?:Definition|Fixpoint|CoFixpoint)\s+(tnum_\w+)")


def download(url, headers=None):
    with urlopen(Request(url, headers=headers or {}), timeout=30) as response:
        return response.read().decode("utf-8")


def linux_head():
    revision = download(LINUX_HEAD, {"Accept": "application/vnd.github.sha"}).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("GitHub did not return a Linux commit SHA")
    return revision


def linux_sources(revision):
    root = f"{LINUX_RAW}/{revision}"
    sources = {path: download(f"{root}/{path}") for path in TNUM_FILES}
    try:
        sources[TNUM_LOG_FILE] = download(f"{root}/{TNUM_LOG_FILE}")
    except HTTPError as error:
        if error.code != 404:
            raise
        # Older snapshots may predate the separate verifier log file.
        sources[TNUM_LOG_FILE] = ""
    return sources


def c_tokens(source):
    return tuple(match[0] for match in C_TOKEN.finditer(source)
                 if not match[0].startswith(("/*", "//")))


def c_function(source, code, declaration):
    depth = 0
    for delimiter in C_DECLARATOR_DELIMITER.finditer(code, declaration.end() - 1):
        if delimiter[0] == "(":
            depth += 1
        elif delimiter[0] == ")":
            depth -= 1
        elif depth == 0:
            break
    else:
        raise ValueError(f"Could not read Linux declaration of {declaration[1]}")

    signature = c_tokens(source[declaration.start():delimiter.start()])
    if delimiter[0] == ";":
        return signature, None

    for brace in C_BRACE.finditer(code, delimiter.start()):
        depth += 1 if brace[0] == "{" else -1
        if depth == 0:
            return signature, c_tokens(source[delimiter.start():brace.end()])
    raise ValueError(f"Could not read Linux implementation of {declaration[1]}")


def linux_inventory(sources):
    symbols = set()
    functions = {}
    for path, source in sources.items():
        code = C_COMMENTS_AND_STRINGS.sub(
            lambda match: re.sub(r"[^\n]", " ", match[0]), source
        )
        for declaration in C_DECLARATION.finditer(code):
            name, macro = declaration.groups()
            symbols.add(name or macro)
            if name and code[declaration.end() - 1] == "(":
                function = c_function(source, code, declaration)
                functions.setdefault(name, {}).setdefault(path, set()).add(function)
    return symbols, functions


def function_changes(previous, current):
    for name in sorted(previous.keys() | current.keys()):
        old = previous.get(name, {})
        new = current.get(name, {})
        paths = [path for path in sorted(old.keys() | new.keys())
                 if old.get(path) != new.get(path)]
        if paths:
            old_records = set().union(*old.values())
            new_records = set().union(*new.values())
            signatures_changed = ({signature for signature, _ in old_records} !=
                                  {signature for signature, _ in new_records})
            bodies_changed = ({body for _, body in old_records if body is not None} !=
                              {body for _, body in new_records if body is not None})
            yield name, signatures_changed, bodies_changed, paths


def rocq_symbols(source):
    code = []
    comment_depth = 0
    for match in ROCQ_TOKEN.finditer(source):
        token = match[0]
        if token == "(*":
            comment_depth += 1
            code.append(" ")
        elif token == "*)":
            comment_depth -= 1
        elif not comment_depth:
            code.append(" " if token.startswith('"') else token)
    if comment_depth:
        raise ValueError("Unbalanced comments in the Rocq model")
    return set(ROCQ_DECLARATION.findall("".join(code)))


def names(symbols):
    return ", ".join(f"`{symbol}`" for symbol in sorted(symbols)) or "None"


def report(baseline, head, previous, current, rocq, head_label="master"):
    old_symbols, old_functions = linux_inventory(previous)
    new_symbols, new_functions = linux_inventory(current)
    if not old_symbols or not new_symbols:
        raise ValueError("Could not find tnum declarations in the Linux sources")
    functions = list(function_changes(old_functions, new_functions))
    changed_files = {path for path in TNUM_FILES if previous[path] != current[path]}
    changed_files.update(path for _, _, _, paths in functions for path in paths)
    mapped = {name: LINUX_TO_ROCQ.get(name, name) for name in new_symbols}
    linux_only = {name for name, counterpart in mapped.items() if counterpart not in rocq}
    rocq_only = rocq.difference(mapped.values())

    print("## Linux tnum upstream check")
    print()
    print(f"- Linux baseline [{baseline[:12]}]({LINUX_REPOSITORY}/commit/{baseline})")
    print(f"- Linux {head_label} [{head[:12]}]({LINUX_REPOSITORY}/commit/{head})")
    print(f"- Linux symbols added since baseline: {names(new_symbols - old_symbols)}")
    print(f"- Linux symbols removed since baseline: {names(old_symbols - new_symbols)}")
    print(f"- Linux symbols without a matching Rocq definition: {names(linux_only)}")
    print(f"- Rocq definitions without a matching Linux symbol: {names(rocq_only)}")
    print()
    if changed_files:
        print("Linux source files changed since the baseline")
        print()
        for path in sorted(changed_files):
            print(f"- `{path}` ([baseline]({LINUX_REPOSITORY}/blob/{baseline}/{path}), "
                  f"[current]({LINUX_REPOSITORY}/blob/{head}/{path}))")
    else:
        print("Linux tnum source files match the baseline.")
    print()
    print("### Linux functions modified since baseline")
    print()
    modified = [(name, signature, body, paths) for name, signature, body, paths in functions
                if name in old_symbols and name in new_symbols]
    for name, signature, body, paths in modified:
        print(f"- {names([name])}")
        print(f"  - Signature: {'modified' if signature else 'unchanged'}")
        print(f"  - Body: {'modified' if body else 'unchanged'}")
        print(f"  - Files: {names(paths)}")
    if not modified:
        print("None.")
    print()
    print("Linux-to-Rocq coverage compares names, with a mapping for the three byte-swap widths.")
    return bool(changed_files), bool(linux_only)


def commit_sha(revision):
    if not re.fullmatch(r"[0-9a-fA-F]{40}", revision):
        raise argparse.ArgumentTypeError("expected a full 40-character Linux commit SHA")
    return revision.lower()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=commit_sha, default=LINUX_BASELINE,
                        help="compare from this Linux commit instead of the pinned baseline")
    parser.add_argument("--head", type=commit_sha,
                        help="compare to this Linux commit instead of the current master")
    parser.add_argument("--fail-on-drift", action="store_true",
                        help="exit with status 1 when monitored Linux sources changed")
    parser.add_argument("--fail-on-missing", action="store_true",
                        help="exit with status 1 when a Linux symbol has no Rocq definition")
    args = parser.parse_args()
    try:
        head = args.head or linux_head()
        current = linux_sources(head)
        previous = current if head == args.baseline else linux_sources(args.baseline)
        rocq = rocq_symbols(ROCQ_MODEL.read_text(encoding="utf-8"))
        drift, missing = report(args.baseline, head, previous, current, rocq,
                                head_label="target" if args.head else "master")
    except (OSError, ValueError) as error:
        print(f"tnum upstream check failed: {error}", file=sys.stderr)
        return 2
    return int((args.fail_on_drift and drift) or (args.fail_on_missing and missing))


if __name__ == "__main__":
    sys.exit(main())
