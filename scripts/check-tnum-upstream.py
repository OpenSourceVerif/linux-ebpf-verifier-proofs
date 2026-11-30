#!/usr/bin/env python3
"""Report Linux tnum changes and compare its symbols with the Rocq model."""

import argparse
from pathlib import Path
import re
import sys
from urllib.request import Request, urlopen


LINUX_REPOSITORY = "https://github.com/torvalds/linux"
LINUX_RAW = "https://raw.githubusercontent.com/torvalds/linux"
LINUX_HEAD = "https://api.github.com/repos/torvalds/linux/commits/master"
LINUX_BASELINE = "4f069ab1ec243e6b60dc438772905855c60774e8"
LINUX_FILES = ("kernel/bpf/tnum.c", "include/linux/tnum.h")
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
    return {path: download(f"{LINUX_RAW}/{revision}/{path}") for path in LINUX_FILES}


def linux_symbols(sources):
    symbols = set()
    for source in sources.values():
        code = C_COMMENTS_AND_STRINGS.sub(
            lambda match: re.sub(r"[^\n]", " ", match[0]), source
        )
        symbols.update(declaration or macro for declaration, macro in C_DECLARATION.findall(code))
    return symbols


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


def report(baseline, head, previous, current, rocq):
    changed_files = [path for path in LINUX_FILES if previous[path] != current[path]]
    old_symbols = linux_symbols(previous)
    new_symbols = linux_symbols(current)
    if not old_symbols or not new_symbols:
        raise ValueError("Could not find tnum declarations in the Linux sources")
    mapped = {name: LINUX_TO_ROCQ.get(name, name) for name in new_symbols}
    linux_only = {name for name, counterpart in mapped.items() if counterpart not in rocq}
    rocq_only = rocq.difference(mapped.values())

    print("## Linux tnum upstream check")
    print()
    print(f"- Linux baseline [{baseline[:12]}]({LINUX_REPOSITORY}/commit/{baseline})")
    print(f"- Linux master [{head[:12]}]({LINUX_REPOSITORY}/commit/{head})")
    print(f"- Linux symbols added since baseline: {names(new_symbols - old_symbols)}")
    print(f"- Linux symbols removed since baseline: {names(old_symbols - new_symbols)}")
    print(f"- Linux symbols without a matching Rocq definition: {names(linux_only)}")
    print(f"- Rocq definitions without a matching Linux symbol: {names(rocq_only)}")
    print()
    if changed_files:
        print("Linux source files changed since the baseline")
        print()
        for path in changed_files:
            print(f"- `{path}` ([baseline]({LINUX_REPOSITORY}/blob/{baseline}/{path}), "
                  f"[current]({LINUX_REPOSITORY}/blob/{head}/{path}))")
    else:
        print("Linux tnum source files match the baseline.")
    print()
    print("Symbol matching checks names only, with a mapping for the three byte-swap widths.")
    return bool(changed_files), bool(linux_only)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fail-on-drift", action="store_true",
                        help="exit with status 1 when either Linux source file changed")
    parser.add_argument("--fail-on-missing", action="store_true",
                        help="exit with status 1 when a Linux symbol has no Rocq definition")
    args = parser.parse_args()
    try:
        head = linux_head()
        current = linux_sources(head)
        previous = current if head == LINUX_BASELINE else linux_sources(LINUX_BASELINE)
        rocq = rocq_symbols(ROCQ_MODEL.read_text(encoding="utf-8"))
        drift, missing = report(LINUX_BASELINE, head, previous, current, rocq)
    except (OSError, ValueError) as error:
        print(f"tnum upstream check failed: {error}", file=sys.stderr)
        return 2
    return int((args.fail_on_drift and drift) or (args.fail_on_missing and missing))


if __name__ == "__main__":
    sys.exit(main())
