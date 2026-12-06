From Coq Require Import List ZArith Lia Bool Btauto.
From Coq Require Import NArith.
From Coq Require Strings.Ascii Strings.String.
From compcert Require Import Integers Values.
From bpf.semantics Require Import ebpfSyntax ebpfBinSem.

From bpf.tnum Require Import tnumZ tnumZ_inv tnumZ_add_sound tnumZ_sub_sound tnumZ_mul_sound tnumZ_udiv_sound tnumZ_umod_sound tnumZ_shift_sound tnumZ_mod_eq.
From bpf.tnum Require Import tnum.

Import ListNotations.

Definition mem_tnum (x: int64) (a: tnum): Prop :=
  Int64.and x (Int64.not (snd a)) = fst a.

Definition gamma_val (v: val) (t: tnum) : Prop :=
  match v with
  | Vlong n => mem_tnum n t
  | _ => False
  end.

Definition wf_tnum (a: tnum): Prop :=
  (Int64.and (fst a) (snd a) = Int64.zero).

(** gamma definition implies wf *)
Lemma mem_imply_wf: forall va ma i,
  mem_tnum i (va, ma) -> wf_tnum (va, ma).
Proof.
  unfold mem_tnum, wf_tnum; simpl.
  intros va ma i Hg.
  subst.
  rewrite Int64.and_assoc.
  rewrite Int64.and_commut with (y := ma).
  rewrite Int64.and_not_self.
  apply Int64.and_zero.
Qed.

Open Scope Z_scope.

(** If [x < y], all bits at and above the most significant [0 -> 1]
    difference between [x] and [y] agree.  This is the bit-order fact used by
    the [j > z] branch of [tnum_step_legacy]. *)
Lemma Int64_ltu_high_bits_eq : forall x y i,
  Int64.ltu x y = true ->
  Int64.size (Int64.and y (Int64.not x)) <= i < Int64.zwordsize ->
  Int64.testbit x i = Int64.testbit y i.
Proof.
  intros x y i Hlt Hi.
  set (p := Int64.and y (Int64.not x)).
  set (k := Int64.size p).
  assert (Hk : 0 <= k <= Int64.zwordsize) by
    (subst k; apply Int64.size_range).
  assert (Hxy : Int64.unsigned x < Int64.unsigned y).
  { apply Int64.ltu_inv in Hlt. lia. }
  assert (Hhigh_yx : Z.shiftr (Int64.unsigned y) k <=
                       Z.shiftr (Int64.unsigned x) k).
  { apply Zbits.Ztestbit_le.
    - apply Z.shiftr_nonneg. apply Int64.unsigned_range_2.
    - intros n Hn Hbit.
      rewrite Z.shiftr_spec in Hbit by lia.
      rewrite Z.shiftr_spec by lia.
      destruct (Coqlib.zlt (n + k) Int64.zwordsize) as [Hword | Hword].
      + change (Int64.testbit y (n + k) = true) in Hbit.
        destruct (Int64.testbit x (n + k)) eqn:Hx; auto.
        exfalso.
        assert (Hpbit : Int64.testbit p (n + k) = true).
        { subst p. rewrite Int64.bits_and by lia.
          rewrite Int64.bits_not by lia.
          rewrite Hbit, Hx. reflexivity. }
        rewrite Int64.bits_size_2 in Hpbit; [discriminate | lia].
      + change (Int64.testbit y (n + k) = true) in Hbit.
        rewrite Int64.bits_above in Hbit by lia. discriminate. }
  assert (Hhigh_xy : Z.shiftr (Int64.unsigned x) k <=
                       Z.shiftr (Int64.unsigned y) k).
  { rewrite !Z.shiftr_div_pow2 by lia.
    apply Z.div_le_mono; [apply Z.pow_pos_nonneg; lia | lia]. }
  assert (Hhigh : Z.shiftr (Int64.unsigned x) k =
                  Z.shiftr (Int64.unsigned y) k) by lia.
  change (Z.testbit (Int64.unsigned x) i =
          Z.testbit (Int64.unsigned y) i).
  assert (Hik : 0 <= i - k).
  { subst k p. lia. }
  pose proof (Z.shiftr_spec (Int64.unsigned x) k (i - k) Hik) as Hsx.
  pose proof (Z.shiftr_spec (Int64.unsigned y) k (i - k) Hik) as Hsy.
  replace (i - k + k) with i in Hsx by lia.
  replace (i - k + k) with i in Hsy by lia.
  rewrite <- Hsx, <- Hsy, Hhigh. reflexivity.
Qed.

(** Unsigned comparison is determined by the most significant bit at which
    the operands differ. *)
Lemma Int64_ltu_msb_iff : forall x y,
  Int64.ltu x y = true <->
  exists k,
    0 <= k < Int64.zwordsize /\
    Int64.testbit x k = false /\
    Int64.testbit y k = true /\
    (forall i, k < i < Int64.zwordsize ->
       Int64.testbit x i = Int64.testbit y i).
Proof.
  intros x y. split.
  - intros Hlt.
    set (p := Int64.and y (Int64.not x)).
    destruct (Int64.bits_size_1 p) as [Hpzero | Hptop].
    + assert (Hxy : x = y).
      { apply Int64.same_bits_eq. intros i Hi.
        apply Int64_ltu_high_bits_eq; [exact Hlt |].
        subst p. rewrite Hpzero, Int64.size_zero. lia. }
      subst y. unfold Int64.ltu in Hlt.
      destruct (Coqlib.zlt (Int64.unsigned x) (Int64.unsigned x));
        [lia | discriminate].
    + exists (Int64.size p - 1).
      assert (Hsize : 0 < Int64.size p <= Int64.zwordsize).
      { pose proof (Int64.size_range p).
        split; [|lia].
        destruct (Coqlib.zeq (Int64.size p) 0); [|lia].
        rewrite e in Hptop. change (Int64.testbit p (-1) = true) in Hptop.
        rewrite Int64.bits_below in Hptop by lia. discriminate. }
      replace (Z.pred (Int64.size p)) with (Int64.size p - 1) in Hptop by lia.
      repeat split; try lia.
      * subst p. rewrite Int64.bits_and in Hptop by lia.
        rewrite Int64.bits_not in Hptop by lia.
        destruct (Int64.testbit y (Int64.size (Int64.and y (Int64.not x)) - 1))
          eqn:Hybit;
          destruct (Int64.testbit x (Int64.size (Int64.and y (Int64.not x)) - 1))
          eqn:Hxbit; simpl in Hptop; try discriminate; reflexivity.
      * subst p. rewrite Int64.bits_and in Hptop by lia.
        rewrite Int64.bits_not in Hptop by lia.
        destruct (Int64.testbit y (Int64.size (Int64.and y (Int64.not x)) - 1))
          eqn:Hybit;
          destruct (Int64.testbit x (Int64.size (Int64.and y (Int64.not x)) - 1))
          eqn:Hxbit; simpl in Hptop; try discriminate; reflexivity.
      * intros i Hi.
        apply Int64_ltu_high_bits_eq; [exact Hlt |].
        subst p. lia.
  - intros (k & Hk & Hxk & Hyk & Hhigher).
    assert (Hneq : x <> y).
    { intro Heq. subst y. congruence. }
    destruct (Z.lt_trichotomy (Int64.unsigned x) (Int64.unsigned y))
      as [Hxy | [Heq | Hyx]].
    + unfold Int64.ltu. destruct (Coqlib.zlt _ _); [reflexivity | lia].
    + exfalso. apply Hneq.
      rewrite <- (Int64.repr_unsigned x), <- (Int64.repr_unsigned y), Heq.
      reflexivity.
    + exfalso.
      assert (Hlt_yx : Int64.ltu y x = true).
      { unfold Int64.ltu. destruct (Coqlib.zlt _ _); [reflexivity | lia]. }
      assert (Hsize : Int64.size (Int64.and x (Int64.not y)) <= k).
      { apply Int64.bits_size_3; [lia |].
        intros i Hi.
        rewrite Int64.bits_and by lia.
        rewrite Int64.bits_not by lia.
        destruct (Coqlib.zeq i k) as [Heqik | Hneqik].
        - subst i. rewrite Hxk, Hyk. reflexivity.
        - rewrite (Hhigher i) by lia.
          destruct (Int64.testbit y i); reflexivity. }
      pose proof (Int64_ltu_high_bits_eq y x k Hlt_yx) as Hequal.
      specialize (Hequal ltac:(lia)). congruence.
Qed.

Lemma Int64_shl_mone_repr_bits : forall k i,
  0 <= k <= Int64.zwordsize ->
  0 <= i < Int64.zwordsize ->
  Int64.testbit (Int64.shl Int64.mone (Int64.repr k)) i =
    if Coqlib.zlt i k then false else true.
Proof.
  intros k i Hk Hi.
  rewrite Int64.bits_shl by lia.
  assert (Hrepr : Int64.unsigned (Int64.repr k) = k).
  { apply Int64.unsigned_repr. split; [lia |].
    change Int64.zwordsize with 64 in Hk.
    change Int64.max_unsigned with 18446744073709551615. lia. }
  rewrite Hrepr.
  destruct (Coqlib.zlt i k); [reflexivity |].
  apply Int64.bits_mone. lia.
Qed.

Lemma tnum_step_flip_mask : forall tv tm z,
  wf_tnum (tv, tm) ->
  Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm) =
  Int64.and (Int64.or tv (Int64.and z tm)) (Int64.not z).
Proof.
  intros tv tm z Hwf.
  unfold wf_tnum in Hwf; cbn [fst snd] in Hwf.
  apply Int64.same_bits_eq. intros i Hi.
  assert (Hwfbit := f_equal (fun x => Int64.testbit x i) Hwf).
  cbn beta in Hwfbit.
  rewrite Int64.bits_and in Hwfbit by lia.
  rewrite Int64.bits_zero in Hwfbit.
  repeat first [rewrite Int64.bits_and by lia |
                rewrite Int64.bits_or by lia |
                rewrite Int64.bits_not by lia].
  destruct (Int64.testbit tv i), (Int64.testbit tm i),
           (Int64.testbit z i); simpl in *; congruence.
Qed.

(** Strict progress for the first internal branch of [tnum_step_legacy]. *)
Lemma tnum_step_j_gt_progress : forall tv tm z,
  wf_tnum (tv, tm) ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = true ->
  let p := Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  Int64.ltu z (Int64.or (Int64.and q z)
                         (Int64.and (Int64.not q) tv)) = true.
Proof.
  intros tv tm z Hwf j Hj p k q.
  assert (Hp : p = Int64.and j (Int64.not z)).
  { subst p j. apply tnum_step_flip_mask. exact Hwf. }
  assert (Hk : 0 < k <= Int64.zwordsize).
  { subst k.
    pose proof (Int64.size_range p) as Hrange.
    pose proof (proj1 (Int64_ltu_msb_iff z j) Hj)
      as (d & Hd & Hzd & Hjd & Hhigher).
    assert (Hpbit : Int64.testbit p d = true).
    { rewrite Hp, Int64.bits_and by lia.
      rewrite Int64.bits_not by lia.
      rewrite Hzd, Hjd. reflexivity. }
    split; [|lia].
    destruct (Coqlib.zeq (Int64.size p) 0); [|lia].
    rewrite Int64.bits_size_2 in Hpbit; [discriminate | lia]. }
  apply Int64_ltu_msb_iff.
  exists (k - 1). repeat split; try lia.
  - assert (Hptop : Int64.testbit p (k - 1) = true).
    { subst k. replace (Int64.size p - 1) with (Z.pred (Int64.size p)) by lia.
      destruct (Int64.bits_size_1 p) as [Hpzero | Htop].
      - rewrite Hpzero, Int64.size_zero in Hk. lia.
      - exact Htop. }
    subst p. repeat (rewrite Int64.bits_and in Hptop by lia).
    repeat (rewrite Int64.bits_not in Hptop by lia).
    destruct (Int64.testbit z (k - 1)), (Int64.testbit tv (k - 1)),
             (Int64.testbit tm (k - 1)); simpl in *; congruence.
  - rewrite Int64.bits_or by lia.
    rewrite Int64.bits_and by lia.
    rewrite Int64.bits_and by lia.
    rewrite Int64.bits_not by lia.
    assert (Hq : Int64.testbit q (k - 1) = false).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      destruct (Coqlib.zlt (k - 1) k); [reflexivity | lia]. }
    rewrite Hq. simpl.
    assert (Hptop : Int64.testbit p (k - 1) = true).
    { subst k. replace (Int64.size p - 1) with (Z.pred (Int64.size p)) by lia.
      destruct (Int64.bits_size_1 p) as [Hpzero | Htop].
      - rewrite Hpzero, Int64.size_zero in Hk. lia.
      - exact Htop. }
    subst p. repeat (rewrite Int64.bits_and in Hptop by lia).
    repeat (rewrite Int64.bits_not in Hptop by lia).
    destruct (Int64.testbit z (k - 1)), (Int64.testbit tv (k - 1)),
             (Int64.testbit tm (k - 1)); simpl in *; congruence.
  - intros i Hi.
    rewrite Int64.bits_or by lia.
    repeat (rewrite Int64.bits_and by lia).
    rewrite Int64.bits_not by lia.
    assert (Hq : Int64.testbit q i = true).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      destruct (Coqlib.zlt i k); [lia | reflexivity]. }
    rewrite Hq. simpl. destruct (Int64.testbit z i); reflexivity.
Qed.

(** Minimality for the first internal branch of [tnum_step_legacy]. *)
Lemma tnum_step_j_gt_minimal : forall tv tm z x,
  wf_tnum (tv, tm) ->
  mem_tnum x (tv, tm) ->
  Int64.ltu z x = true ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = true ->
  let p := Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  let r := Int64.or (Int64.and q z) (Int64.and (Int64.not q) tv) in
  Int64.unsigned r <= Int64.unsigned x.
Proof.
  intros tv tm z x Hwf Hmem Hzx j Hzj p k q r.
  assert (Hk : 0 < k <= Int64.zwordsize).
  { subst k p.
    pose proof (Int64.size_range
      (Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm))) as Hrng.
    pose proof (proj1 (Int64_ltu_msb_iff z j) Hzj)
      as (d & Hd & Hzd & Hjd & Hhigher).
    assert (Hpbit :
      Int64.testbit
        (Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm)) d = true).
    { unfold j in Hjd.
      rewrite Int64.bits_or in Hjd by lia.
      rewrite Int64.bits_and in Hjd by lia.
      repeat (rewrite Int64.bits_and by lia).
      repeat (rewrite Int64.bits_not by lia).
      assert (Hwfbit := f_equal (fun w => Int64.testbit w d) Hwf).
      unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit.
      cbn beta in Hwfbit. rewrite Int64.bits_and in Hwfbit by lia.
      rewrite Int64.bits_zero in Hwfbit.
      destruct (Int64.testbit z d), (Int64.testbit tv d),
               (Int64.testbit tm d); simpl in *; congruence. }
    split; [|lia].
    destruct (Coqlib.zeq
      (Int64.size (Int64.and (Int64.and (Int64.not z) tv) (Int64.not tm))) 0);
      [|lia].
    rewrite Int64.bits_size_2 in Hpbit; [discriminate | lia]. }
  destruct (Z.lt_trichotomy (Int64.unsigned r) (Int64.unsigned x))
    as [Hrx | [Heq | Hxr]]; try lia.
  exfalso.
  assert (Hlt_xr : Int64.ltu x r = true).
  { unfold Int64.ltu. destruct (Coqlib.zlt _ _); [reflexivity | lia]. }
  pose proof (proj1 (Int64_ltu_msb_iff x r) Hlt_xr)
    as (e & He & Hxe & Hre & Hhigher_xr).
  destruct (Coqlib.zlt e k) as [Helow | Hehigh].
  - assert (Hq : Int64.testbit q e = false).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      destruct (Coqlib.zlt e k); [reflexivity | lia]. }
    unfold r in Hre.
    rewrite Int64.bits_or in Hre by lia.
    repeat (rewrite Int64.bits_and in Hre by lia).
    rewrite Int64.bits_not in Hre by lia.
    rewrite Hq in Hre. simpl in Hre.
    unfold mem_tnum in Hmem; cbn [fst snd] in Hmem.
    assert (Hmembit := f_equal (fun w => Int64.testbit w e) Hmem).
    cbn beta in Hmembit.
    rewrite Int64.bits_and in Hmembit by lia.
    rewrite Int64.bits_not in Hmembit by lia.
    rewrite Hre, Hxe in Hmembit. discriminate.
  - assert (Hq : Int64.testbit q e = true).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      destruct (Coqlib.zlt e k); [lia | reflexivity]. }
    assert (Hze : Int64.testbit z e = true).
    { unfold r in Hre.
      rewrite Int64.bits_or in Hre by lia.
      repeat (rewrite Int64.bits_and in Hre by lia).
      rewrite Int64.bits_not in Hre by lia.
      rewrite Hq in Hre. simpl in Hre.
      destruct (Int64.testbit z e); simpl in Hre; congruence. }
    pose proof (proj1 (Int64_ltu_msb_iff z x) Hzx)
      as (d & Hd & Hzd & Hxd & Hhigher_zx).
    assert (Hed : e < d).
    { destruct (Z.lt_trichotomy e d) as [|[Heqd|Hde]]; auto.
      - subst d. congruence.
      - specialize (Hhigher_zx e ltac:(lia)). congruence. }
    assert (Hqd : Int64.testbit q d = true).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      destruct (Coqlib.zlt d k); [lia | reflexivity]. }
    specialize (Hhigher_xr d ltac:(lia)).
    unfold r in Hhigher_xr.
    rewrite Int64.bits_or in Hhigher_xr by lia.
    repeat (rewrite Int64.bits_and in Hhigher_xr by lia).
    rewrite Int64.bits_not in Hhigher_xr by lia.
    rewrite Hqd, Hzd, Hxd in Hhigher_xr. discriminate.
Qed.

(** Every value returned by [tnum_step_legacy] is a member of its input tnum. *)
Theorem tnum_step_legacy_sound : forall t z,
  wf_tnum t ->
  mem_tnum (tnum_step_legacy t z) t.
Proof.
  intros [tv tm] z Hwf.
  unfold tnum_step_legacy; cbn [fst snd].
  destruct (negb (Int64.ltu z (Int64.or tv tm))) eqn:Hmax.
  - unfold mem_tnum; cbn [fst snd].
    apply Int64.same_bits_eq. intros n Hn.
    assert (Hwfbit := f_equal (fun x => Int64.testbit x n) Hwf).
    unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit.
    cbn beta in Hwfbit.
    rewrite Int64.bits_and in Hwfbit by lia.
    rewrite Int64.bits_zero in Hwfbit.
    rewrite Int64.bits_and by lia.
    rewrite Int64.bits_not by lia.
    rewrite Int64.bits_or by lia.
    destruct (Int64.testbit tv n), (Int64.testbit tm n);
      simpl in *; congruence.
  - destruct (Int64.ltu z tv) eqn:Hmin.
    + unfold mem_tnum; cbn [fst snd].
      apply Int64.same_bits_eq. intros n Hn.
      assert (Hwfbit := f_equal (fun x => Int64.testbit x n) Hwf).
      unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit.
      cbn beta in Hwfbit.
      rewrite Int64.bits_and in Hwfbit by lia.
      rewrite Int64.bits_zero in Hwfbit.
      rewrite Int64.bits_and by lia.
      rewrite Int64.bits_not by lia.
      destruct (Int64.testbit tv n), (Int64.testbit tm n);
        simpl in *; congruence.
    + set (j := Int64.or tv (Int64.and z tm)).
      destruct (Int64.ltu z j) eqn:Hj.
      * set (p := Int64.and (Int64.and (Int64.not z) tv)
                            (Int64.not tm)).
        set (ks := Int64.size p).
        set (q := Int64.shl Int64.mone (Int64.repr ks)).
        assert (Hp : p = Int64.and j (Int64.not z)).
        { subst p j. apply tnum_step_flip_mask. exact Hwf. }
        assert (Hks : 0 <= ks <= Int64.zwordsize).
        { subst ks. apply Int64.size_range. }
        assert (Hks_repr : Int64.unsigned (Int64.repr ks) = ks).
        { apply Int64.unsigned_repr. split; [lia |].
          change Int64.zwordsize with 64 in Hks.
          change Int64.max_unsigned with 18446744073709551615. lia. }
        unfold mem_tnum; cbn [fst snd].
        apply Int64.same_bits_eq. intros n Hn.
        assert (Hwfbit := f_equal (fun x => Int64.testbit x n) Hwf).
        unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit.
        cbn beta in Hwfbit.
        rewrite Int64.bits_and in Hwfbit by lia.
        rewrite Int64.bits_zero in Hwfbit.
        repeat first [rewrite Int64.bits_and by lia |
                      rewrite Int64.bits_or by lia |
                      rewrite Int64.bits_not by lia].
        destruct (Coqlib.zlt n ks) as [Hlow | Hhigh].
        -- assert (Hq : Int64.testbit q n = false).
           { subst q. rewrite Int64.bits_shl by lia.
             rewrite Hks_repr.
             destruct (Coqlib.zlt n ks); [reflexivity | lia]. }
           rewrite Hq.
           destruct (Int64.testbit tv n), (Int64.testbit tm n),
                    (Int64.testbit z n); simpl in *; congruence.
        -- assert (Hzj : Int64.testbit z n = Int64.testbit j n).
           { apply Int64_ltu_high_bits_eq; [exact Hj |].
             rewrite <- Hp. subst ks. lia. }
           unfold j in Hzj.
           rewrite Int64.bits_or in Hzj by lia.
           rewrite Int64.bits_and in Hzj by lia.
           destruct (Int64.testbit tv n), (Int64.testbit tm n),
                    (Int64.testbit z n), (Int64.testbit q n);
             simpl in *; try congruence.
      * unfold mem_tnum; cbn [fst snd].
        apply Int64.same_bits_eq. intros n Hn.
        assert (Hwfbit := f_equal (fun x => Int64.testbit x n) Hwf).
        unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit.
        cbn beta in Hwfbit.
        rewrite Int64.bits_and in Hwfbit by lia.
        rewrite Int64.bits_zero in Hwfbit.
        repeat first [rewrite Int64.bits_and by lia |
                      rewrite Int64.bits_or by lia |
                      rewrite Int64.bits_not by lia].
        destruct (Int64.testbit tv n), (Int64.testbit tm n);
          simpl in *; try congruence.
        all: btauto.
Qed.

Lemma land_ub : forall x y,
    0 <= x ->
    0 <= y ->
    Z.land x y <= x.
Proof.
  intros.
  destruct x; destruct y;  try lia.
  - simpl. lia.
  - rewrite Z.land_0_l. lia.
  - rewrite Z.land_0_r. lia.
  - simpl. clear.  revert p0.
    induction p; destruct p0;
      try specialize (IHp p0); simpl; try lia.
Qed.

Lemma Zland_and : forall x y,
    Z.land (Int64.unsigned x) (Int64.unsigned y) = Int64.unsigned (Int64.and x y).
Proof.
  intros.
  unfold Int64.and.
  rewrite Int64.unsigned_repr_eq.
  rewrite Z.mod_small.
  split.
  rewrite Z.land_nonneg.
  assert (Rx := Int64.unsigned_range x).
  assert (Ry := Int64.unsigned_range y).
  split.
  - lia.
  - eapply Z.le_lt_trans.
    apply land_ub. lia.
    lia. lia.
Qed.

Lemma Zlor_or : forall x y,
    Z.lor (Int64.unsigned x) (Int64.unsigned y) = Int64.unsigned (Int64.or x y).
Proof.
  intros.
  unfold Int64.or.
  rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with (2^64).
  apply Z.bits_inj; unfold Z.eqf; intros.
  assert (n < 0 \/ 0 <= n < 64 \/ n >= 64) by lia.
  destruct H as [H | [H | H]].
  - repeat rewrite Z.testbit_neg_r; auto.
  - rewrite Z.mod_pow2_bits_low; reflexivity + lia.
  - rewrite Z.lor_spec.
    rewrite <- (Z.mod_small (Int64.unsigned x) (2^64)).
    2:{ apply Int64.unsigned_range. }
    rewrite <- (Z.mod_small (Int64.unsigned y) (2^64)).
    2:{ apply Int64.unsigned_range. }
    rewrite !Z.mod_pow2_bits_high; try lia.
Qed.

Lemma Zlnot_not : forall x,
    forall n , 0 <= n < Int64.zwordsize ->
    Z.testbit (Z.lnot (Int64.unsigned x)) n = Z.testbit (Int64.unsigned (Int64.not x)) n.
Proof.
  intros.
  change (Z.testbit (Int64.unsigned (Int64.not x)))
    with  (Int64.testbit (Int64.not x)).
  rewrite Int64.bits_not by lia.
  rewrite Z.lnot_spec by lia.
  reflexivity.
Qed.

Lemma mem_tnum_range: forall x a, mem_tnum x a ->
  Int64.unsigned (fst a) + Int64.unsigned (snd a) <= Int64.max_unsigned.
Proof.
  intros. apply mem_imply_wf in H. clear x.
  unfold wf_tnum in H; simpl in H.
  assert (Int64.unsigned (Int64.and (fst a) (snd a)) = Int64.unsigned (Int64.zero)).
  { f_equal. apply H. }
  rewrite <- Zland_and in H0.
  rewrite Int64.unsigned_zero in H0.
  apply (Z.add_nocarry_lt_pow2 _ _ 64) in H0.
  - unfold Int64.max_unsigned; simpl. lia.
  - apply Int64.unsigned_range.
  - apply Int64.unsigned_range.
Qed.


(** [to_tnumZ] and [of_tnumZ] link tnum over int64 and Z *)

Definition to_tnumZ (x : tnum)  :=
  (Int64.unsigned (fst x) ,
    Int64.unsigned (snd x)).

Definition of_tnumZ (x : tnumZ.tnum)  :=
  (Int64.repr (fst x) , Int64.repr (snd x)).

Lemma tnumZ_tnum_id_eq : forall x,
  to_tnumZ (of_tnumZ x) = mod_pair x Int64.modulus.
Proof.
  intros. unfold mod_pair.
  unfold to_tnumZ, of_tnumZ. simpl.
  f_equal; apply Int64.unsigned_repr_eq; lia.
Qed.

Lemma tnum_tnumZ_id : forall x,
  of_tnumZ (to_tnumZ x) = x.
Proof.
  intros.
  unfold to_tnumZ, of_tnumZ. simpl.
  rewrite surjective_pairing.
  f_equal; apply Int64.repr_unsigned.
Qed.

Lemma tnum_shiftl_eq: forall x,
  tnum_lshift x Int64.one = of_tnumZ (tnumZ.tnum_lshift (to_tnumZ x) 1).
Proof.
  intros. unfold tnum_lshift, tnumZ.tnum_lshift.
  unfold of_tnumZ. f_equal.
Qed.

Lemma tnum_shiftr_eq: forall x,
  tnum_rshift x Int64.one = of_tnumZ (tnumZ.tnum_rshift (to_tnumZ x) 1).
Proof.
  intros. unfold tnum_rshift, tnumZ.tnum_rshift.
  unfold of_tnumZ. f_equal.
Qed.

Lemma to_tnumZ_ifelse: forall (c : bool) x1 x2,
  to_tnumZ (if c then x1 else x2) = if c then (to_tnumZ x1) else (to_tnumZ x2).
Proof.
  intros. destruct c; reflexivity.
Qed.

Lemma mem_tnum_gamma : forall i a,
    mem_tnum i a ->
    gamma (to_tnumZ a) (Int64.unsigned i).
Proof.
  unfold mem_tnum,gamma.
  intros.
  unfold to_tnumZ.
  rewrite <- H.
  simpl.
  rewrite <- Zland_and.
  apply Z.bits_inj.
  unfold Z.eqf. intros.
  rewrite! Z.land_spec.
  change (Z.testbit (Int64.unsigned i) n) with (Int64.testbit i n).
  assert (n < 0 \/ n >= Int64.zwordsize \/ 0 <= n < Int64.zwordsize) by lia.
  destruct H0 as [N | [N | N]].
  - rewrite Int64.bits_below by lia.
    reflexivity.
  - rewrite Int64.bits_above by lia.
    reflexivity.
  - f_equal.
    apply Zlnot_not;auto.
Qed.

Lemma testbit_add : forall i x y,
    0 <= i < Int64.zwordsize ->
    Int64.testbit (Int64.add x y) i =
      Z.testbit (Int64.unsigned x + Int64.unsigned y) i.
Proof.
  intros. unfold Int64.add.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

Lemma testbit_sub : forall i x y,
    0 <= i < Int64.zwordsize ->
    Int64.testbit (Int64.sub x y) i =
      Z.testbit (Int64.unsigned x - Int64.unsigned y) i.
Proof.
  intros. unfold Int64.sub.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

Lemma testbit_mul : forall i x y,
    0 <= i < Int64.zwordsize ->
    Int64.testbit (Int64.mul x y) i =
      Z.testbit (Int64.unsigned x * Int64.unsigned y) i.
Proof.
  intros. unfold Int64.mul.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

Lemma testbit_divu : forall i x y,
    0 <= i < Int64.zwordsize ->
    Int64.testbit (Int64.divu x y) i =
      Z.testbit (Z.div (Int64.unsigned x) (Int64.unsigned y)) i.
Proof.
  intros. unfold Int64.divu.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

Lemma testbit_modu : forall i x y,
    0 <= i < Int64.zwordsize ->
    Int64.testbit (Int64.modu x y) i =
      Z.testbit (Z.modulo (Int64.unsigned x) (Int64.unsigned y)) i.
Proof.
  intros. unfold Int64.modu.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

(*
Lemma add_carry_bit_low : forall x1 x2 y1 y2 n c,
    (forall i, (i < n)%nat -> Z.testbit x1 (Z.of_nat i)  =
                                Z.testbit x2 (Z.of_nat i)) ->
    (forall i, (i < n)%nat -> Z.testbit y1 (Z.of_nat i)  =
                                Z.testbit y2 (Z.of_nat i)) ->
  add_carry_bit x1 y1 c n = add_carry_bit x2 y2 c n.
Proof.
  induction n.
  - simpl. reflexivity.
  - simpl.
    intros.
    rewrite IHn.
    rewrite H.
    rewrite H0.
    reflexivity.
    lia. lia.
    intros.
    apply H. lia. intros. apply H0. lia.
Qed.
*)

Lemma testbit_pow2 : forall n i a,
    0 <= i < n ->
    Z.testbit a i = Z.testbit (a + 2 ^ n) i.
Proof.
  intros.
  apply (Z_testbit_mod _ _ _ _ H).
  rewrite <- (Z_mod_plus _ 1).
  rewrite Z.mul_1_l. reflexivity.
  lia.
Qed.

(** Carry generated by adding [2^k].  These three lemmas isolate the
    ripple-carry argument used by the second internal branch of
    [tnum_step_legacy]. *)
Lemma add_carry_pow2_below : forall x k n,
    (n <= k)%nat ->
    add_carry_bit x (2 ^ Z.of_nat k) false n = false.
Proof.
  intros x k n; induction n as [|n IH]; intros Hnk; [reflexivity |].
  rewrite carry_bit_rew; cbv zeta.
  rewrite IH by lia.
  rewrite Z.pow2_bits_eqb by lia.
  replace (Z.of_nat k =? Z.of_nat n)%Z with false
    by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.testbit x (Z.of_nat n)); reflexivity.
Qed.

Lemma add_carry_pow2_chain : forall x k c n,
    (k < n <= c)%nat ->
    (forall i, (k <= i < c)%nat ->
       Z.testbit x (Z.of_nat i) = true) ->
    add_carry_bit x (2 ^ Z.of_nat k) false n = true.
Proof.
  intros x k c n; induction n as [|n IH]; intros Hn Hones; [lia |].
  rewrite carry_bit_rew; cbv zeta.
  destruct (Nat.eq_dec n k) as [Heq | Hneq].
  - subst n.
    rewrite add_carry_pow2_below by lia.
    rewrite Z.pow2_bits_eqb by lia.
    rewrite Z.eqb_refl.
    rewrite Hones by lia. reflexivity.
  - rewrite IH by lia + exact Hones.
    rewrite Z.pow2_bits_eqb by lia.
    replace (Z.of_nat k =? Z.of_nat n)%Z with false
      by (symmetry; apply Z.eqb_neq; lia).
    rewrite Hones by lia. reflexivity.
Qed.

Lemma add_carry_pow2_above : forall x k c n,
    (k <= c < n)%nat ->
    (forall i, (k <= i < c)%nat ->
       Z.testbit x (Z.of_nat i) = true) ->
    Z.testbit x (Z.of_nat c) = false ->
    add_carry_bit x (2 ^ Z.of_nat k) false n = false.
Proof.
  intros x k c n; induction n as [|n IH]; intros Hn Hones Hc; [lia |].
  rewrite carry_bit_rew; cbv zeta.
  destruct (Nat.eq_dec n c) as [Heq | Hneq].
  - subst n. rewrite Hc.
    destruct (Nat.eq_dec k c) as [Hkc | Hkc].
    + subst c. rewrite add_carry_pow2_below by lia.
      rewrite Z.pow2_bits_eqb by lia. rewrite Z.eqb_refl. reflexivity.
    + rewrite (add_carry_pow2_chain x k c c) by lia + exact Hones.
      rewrite Z.pow2_bits_eqb by lia.
      replace (Z.of_nat k =? Z.of_nat c)%Z with false
        by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - rewrite IH by lia + exact Hones + exact Hc.
    rewrite Z.pow2_bits_eqb by lia.
    replace (Z.of_nat k =? Z.of_nat n)%Z with false
      by (symmetry; apply Z.eqb_neq; lia).
    destruct (Z.testbit x (Z.of_nat n)); reflexivity.
Qed.

Lemma Z_add_pow2_chain_bits : forall x k c n,
    (k <= c)%nat ->
    (forall i, (k <= i < c)%nat ->
       Z.testbit x (Z.of_nat i) = true) ->
    Z.testbit x (Z.of_nat c) = false ->
    Z.testbit (x + 2 ^ Z.of_nat k) (Z.of_nat n) =
      if Nat.ltb n k then Z.testbit x (Z.of_nat n)
      else if Nat.ltb n c then false
      else if Nat.eqb n c then true
      else Z.testbit x (Z.of_nat n).
Proof.
  intros x k c n Hkc Hones Hc.
  rewrite Ztestbit_add_sound by lia.
  rewrite Nat2Z.id.
  rewrite Z.pow2_bits_eqb by lia.
  destruct (Nat.lt_trichotomy n k) as [Hnk | [Hnk | Hkn]].
  - replace (n <? k)%nat with true
      by (symmetry; apply Nat.ltb_lt; exact Hnk).
    replace (Z.of_nat k =? Z.of_nat n)%Z with false
      by (symmetry; apply Z.eqb_neq; lia).
    rewrite add_carry_pow2_below by lia.
    destruct (Z.testbit x (Z.of_nat n)); reflexivity.
  - subst n. rewrite Nat.ltb_irrefl.
    destruct (Nat.eq_dec k c) as [Heq | Hneq].
    + subst c.
      rewrite Nat.ltb_irrefl, Nat.eqb_refl, Z.eqb_refl.
      rewrite add_carry_pow2_below by lia. rewrite Hc. reflexivity.
    + assert (Hlt : (k < c)%nat) by lia.
      replace (k <? c)%nat with true
        by (symmetry; apply Nat.ltb_lt; exact Hlt).
      rewrite Z.eqb_refl, add_carry_pow2_below by lia.
      rewrite Hones by lia. reflexivity.
  - replace (n <? k)%nat with false
      by (symmetry; apply Nat.ltb_ge; lia).
    destruct (Nat.lt_trichotomy n c) as [Hnc | [Hnc | Hcn]].
    + replace (n <? c)%nat with true
        by (symmetry; apply Nat.ltb_lt; exact Hnc).
      replace (Z.of_nat k =? Z.of_nat n)%Z with false
        by (symmetry; apply Z.eqb_neq; lia).
      rewrite (add_carry_pow2_chain x k c n) by lia + exact Hones.
      rewrite Hones by lia. reflexivity.
    + subst n. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
      replace (Z.of_nat k =? Z.of_nat c)%Z with false
        by (symmetry; apply Z.eqb_neq; lia).
      rewrite (add_carry_pow2_chain x k c c) by lia + exact Hones.
      rewrite Hc. reflexivity.
    + replace (n <? c)%nat with false
        by (symmetry; apply Nat.ltb_ge; lia).
      replace (n =? c)%nat with false
        by (symmetry; apply Nat.eqb_neq; lia).
      replace (Z.of_nat k =? Z.of_nat n)%Z with false
        by (symmetry; apply Z.eqb_neq; lia).
      rewrite (add_carry_pow2_above x k c n) by lia + exact Hones + exact Hc.
      destruct (Z.testbit x (Z.of_nat n)); reflexivity.
Qed.

Fixpoint first_true_up_to (f : nat -> bool) (n : nat) : option nat :=
  match n with
  | O => if f O then Some O else None
  | S n' =>
      match first_true_up_to f n' with
      | Some i => Some i
      | None => if f (S n') then Some (S n') else None
      end
  end.

Lemma first_true_up_to_spec : forall f n,
  match first_true_up_to f n with
  | Some c =>
      (c <= n)%nat /\ f c = true /\
      (forall i, (i < c)%nat -> f i = false)
  | None => forall i, (i <= n)%nat -> f i = false
  end.
Proof.
  intros f n; induction n as [|n IH].
  - simpl. destruct (f O) eqn:Hf; simpl.
    + split; [lia |]. split; [exact Hf |]. intros i Hi. lia.
    + intros i Hi. assert (i = O) by lia. subst i. exact Hf.
  - simpl. destruct (first_true_up_to f n) as [c|] eqn:Hfirst.
    + destruct IH as (Hcn & Hfc & Hmin).
      repeat split; try lia; assumption.
    + destruct (f (S n)) eqn:Hsn; simpl.
      * split; [lia |]. split; [exact Hsn |]. intros i Hi.
        assert ((i <= n)%nat) by lia. apply IH; assumption.
      * intros i Hi. destruct (Nat.eq_dec i (S n)) as [Heq | Hneq].
        -- subst i. exact Hsn.
        -- apply IH. lia.
Qed.

Lemma first_true_up_to_exists : forall f d,
  f d = true ->
  exists c,
    (c <= d)%nat /\ f c = true /\
    (forall i, (i < c)%nat -> f i = false).
Proof.
  intros f d Hfd.
  pose proof (first_true_up_to_spec f d) as Hspec.
  destruct (first_true_up_to f d) as [c|] eqn:Hfirst.
  - exists c. exact Hspec.
  - specialize (Hspec d ltac:(lia)). congruence.
Qed.

Lemma Int64_unsigned_shl_one_repr_nat : forall k,
  (k < 64)%nat ->
  Int64.unsigned (Int64.shl Int64.one (Int64.repr (Z.of_nat k))) =
    2 ^ Z.of_nat k.
Proof.
  intros k Hk.
  unfold Int64.shl.
  rewrite Int64.unsigned_repr_eq.
  rewrite Int64.unsigned_one.
  rewrite Int64.unsigned_repr by
    (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Z.shiftl_1_l by lia.
  apply Z.mod_small. split.
  - apply Z.pow_nonneg; lia.
  - change Int64.modulus with (2 ^ 64).
    apply Z.pow_lt_mono_r; lia.
Qed.

Lemma Int64_add_shl_one_chain_bits : forall v k c n,
  (k <= c)%nat -> (c < 64)%nat -> (n < 64)%nat ->
  (forall i, (k <= i < c)%nat ->
     Int64.testbit v (Z.of_nat i) = true) ->
  Int64.testbit v (Z.of_nat c) = false ->
  Int64.testbit
    (Int64.add v (Int64.shl Int64.one (Int64.repr (Z.of_nat k))))
    (Z.of_nat n) =
    if Nat.ltb n k then Int64.testbit v (Z.of_nat n)
    else if Nat.ltb n c then false
    else if Nat.eqb n c then true
    else Int64.testbit v (Z.of_nat n).
Proof.
  intros v k c n Hkc Hc64 Hn64 Hones Hzero.
  rewrite testbit_add by (change Int64.zwordsize with 64; lia).
  rewrite Int64_unsigned_shl_one_repr_nat by lia.
  apply Z_add_pow2_chain_bits; [exact Hkc | |].
  - intros i Hi. change (Int64.testbit v (Z.of_nat i) = true).
    apply Hones. exact Hi.
  - change (Int64.testbit v (Z.of_nat c) = false). exact Hzero.
Qed.

Lemma tnum_step_drop_mask : forall tv tm z,
  Int64.and (Int64.and z (Int64.not tv)) (Int64.not tm) =
  Int64.and z (Int64.not (Int64.or tv (Int64.and z tm))).
Proof.
  intros tv tm z. apply Int64.same_bits_eq. intros i Hi.
  repeat first [rewrite Int64.bits_and by lia |
                rewrite Int64.bits_or by lia |
                rewrite Int64.bits_not by lia].
  destruct (Int64.testbit tv i), (Int64.testbit tm i),
           (Int64.testbit z i); reflexivity.
Qed.

Lemma Int64_ltu_false_high_bits_eq : forall x y i,
  Int64.ltu x y = false ->
  Int64.size (Int64.and x (Int64.not y)) <= i < Int64.zwordsize ->
  Int64.testbit x i = Int64.testbit y i.
Proof.
  intros x y i Hnlt Hi.
  destruct (Z.lt_trichotomy (Int64.unsigned x) (Int64.unsigned y))
    as [Hxy | [Heq | Hyx]].
  - unfold Int64.ltu in Hnlt. destruct (Coqlib.zlt _ _); lia + discriminate.
  - assert (x = y).
    { rewrite <- (Int64.repr_unsigned x), <- (Int64.repr_unsigned y), Heq.
      reflexivity. }
    subst y. reflexivity.
  - apply eq_sym. apply Int64_ltu_high_bits_eq.
    + unfold Int64.ltu. destruct (Coqlib.zlt _ _); lia + reflexivity.
    + exact Hi.
Qed.

(** In the carry branch there is a least unknown bit [c >= k] at which
    [z] is zero.  All bits of [v] from [k] through [c-1] are one, so adding
    [2^k] stops exactly at [c]. *)
Lemma tnum_step_j_le_pivot : forall tv tm z,
  wf_tnum (tv, tm) ->
  Int64.ltu z (Int64.or tv tm) = true ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = false ->
  let p := Int64.and (Int64.and z (Int64.not tv)) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  let v := Int64.or (Int64.and (Int64.and q tm) z)
                    (Int64.and q (Int64.not tm)) in
  exists kn c,
    Z.of_nat kn = k /\
    (kn <= c < 64)%nat /\
    Int64.testbit tm (Z.of_nat c) = true /\
    Int64.testbit z (Z.of_nat c) = false /\
    Int64.testbit v (Z.of_nat c) = false /\
    (forall i, (kn <= i < c)%nat ->
       Int64.testbit v (Z.of_nat i) = true) /\
    (forall i, (i < kn)%nat ->
       Int64.testbit v (Z.of_nat i) = false) /\
    (forall i, (kn <= i < 64)%nat ->
       Int64.testbit z (Z.of_nat i) =
       Int64.testbit j (Z.of_nat i)).
Proof.
  intros tv tm z Hwf Hztmax j Hj p k q v.
  assert (Hp : p = Int64.and z (Int64.not j)).
  { subst p j. apply tnum_step_drop_mask. }
  assert (Hk : 0 <= k <= Int64.zwordsize).
  { subst k. apply Int64.size_range. }
  assert (Hhigh : forall i, k <= i < Int64.zwordsize ->
      Int64.testbit z i = Int64.testbit j i).
  { intros i Hi. apply Int64_ltu_false_high_bits_eq; [exact Hj |].
    rewrite <- Hp. subst k. exact Hi. }
  pose proof (proj1 (Int64_ltu_msb_iff z (Int64.or tv tm)) Hztmax)
    as (d & Hd & Hzd & Hmaxd & Hhigher).
  assert (Hpd_high : forall i, d <= i < Int64.zwordsize ->
      Int64.testbit p i = false).
  { intros i Hi.
    subst p. repeat first [rewrite Int64.bits_and by lia |
                          rewrite Int64.bits_or by lia |
                          rewrite Int64.bits_not by lia].
    destruct (Coqlib.zeq i d) as [Heq | Hneq].
    - subst i. rewrite Hzd. reflexivity.
    - specialize (Hhigher i ltac:(lia)).
      rewrite Int64.bits_or in Hhigher by lia.
      destruct (Int64.testbit z i), (Int64.testbit tv i),
               (Int64.testbit tm i); simpl in *; congruence. }
  assert (Hkd : k <= d).
  { subst k. apply Int64.bits_size_3; [lia |]. intros i Hi.
    apply Hpd_high. lia. }
  assert (Hjd : Int64.testbit j d = false).
  { rewrite <- (Hhigh d ltac:(lia)). exact Hzd. }
  assert (Htmd : Int64.testbit tm d = true).
  { unfold j in Hjd. rewrite Int64.bits_or in Hjd by lia.
    rewrite Int64.bits_and in Hjd by lia.
    rewrite Int64.bits_or in Hmaxd by lia.
    assert (Hwfbit := f_equal (fun w => Int64.testbit w d) Hwf).
    unfold wf_tnum in Hwfbit; cbn [fst snd] in Hwfbit; cbn beta in Hwfbit.
    rewrite Int64.bits_and in Hwfbit by lia.
    rewrite Int64.bits_zero in Hwfbit.
    rewrite Hzd in Hjd.
    destruct (Int64.testbit tv d), (Int64.testbit tm d);
      simpl in *; congruence. }
  set (avail := Int64.and (Int64.and q tm) (Int64.not z)).
  assert (Hqd : Int64.testbit q d = true).
  { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
    destruct (Coqlib.zlt d k); [lia | reflexivity]. }
  assert (Havaild : Int64.testbit avail d = true).
  { subst avail. repeat first [rewrite Int64.bits_and by lia |
                              rewrite Int64.bits_not by lia].
    rewrite Hqd, Htmd, Hzd. reflexivity. }
  set (f := fun n : nat => Int64.testbit avail (Z.of_nat n)).
  assert (Hfd : f (Z.to_nat d) = true).
  { unfold f. replace (Z.of_nat (Z.to_nat d)) with d by lia. exact Havaild. }
  destruct (first_true_up_to_exists f (Z.to_nat d) Hfd)
    as (c & Hcd & Hfc & Hfirst).
  set (kn := Z.to_nat k).
  assert (HknZ : Z.of_nat kn = k).
  { subst kn. apply Z2Nat.id. lia. }
  assert (Hc64 : (c < 64)%nat).
  { eapply Nat.le_lt_trans; [exact Hcd |].
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. change Int64.zwordsize with 64 in Hd. lia. }
  assert (Hfc_bits : Int64.testbit q (Z.of_nat c) = true /\
                     Int64.testbit tm (Z.of_nat c) = true /\
                     Int64.testbit z (Z.of_nat c) = false).
  { subst f avail. simpl in Hfc.
    repeat first [rewrite Int64.bits_and in Hfc by lia |
                  rewrite Int64.bits_not in Hfc by lia].
    destruct (Int64.testbit q (Z.of_nat c)),
             (Int64.testbit tm (Z.of_nat c)),
             (Int64.testbit z (Z.of_nat c)); simpl in Hfc;
      try discriminate; repeat split; reflexivity. }
  destruct Hfc_bits as (Hqc & Htmc & Hzc).
  assert (Hknc : (kn <= c)%nat).
  { destruct (Nat.le_gt_cases kn c); auto.
    assert (Int64.testbit q (Z.of_nat c) = false).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      rewrite <- HknZ. destruct (Coqlib.zlt (Z.of_nat c) (Z.of_nat kn));
        [reflexivity | lia]. }
    congruence. }
  exists kn, c. repeat split; try assumption.
  - subst v. repeat first [rewrite Int64.bits_and by lia |
                          rewrite Int64.bits_or by lia |
                          rewrite Int64.bits_not by lia].
    rewrite Hqc, Htmc, Hzc. reflexivity.
  - intros i Hi.
    assert (Hqi : Int64.testbit q (Z.of_nat i) = true).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      rewrite <- HknZ. destruct (Coqlib.zlt (Z.of_nat i) (Z.of_nat kn));
        [lia | reflexivity]. }
    assert (Havi : Int64.testbit avail (Z.of_nat i) = false).
    { specialize (Hfirst i ltac:(lia)). subst f. exact Hfirst. }
    subst v avail.
    repeat first [rewrite Int64.bits_and in Havi by lia |
                  rewrite Int64.bits_not in Havi by lia].
    repeat first [rewrite Int64.bits_and by lia |
                  rewrite Int64.bits_or by lia |
                  rewrite Int64.bits_not by lia].
    rewrite Hqi in *.
    destruct (Int64.testbit tm (Z.of_nat i)),
             (Int64.testbit z (Z.of_nat i)); simpl in *; congruence.
  - intros i Hi.
    assert (Hqi : Int64.testbit q (Z.of_nat i) = false).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      rewrite <- HknZ. destruct (Coqlib.zlt (Z.of_nat i) (Z.of_nat kn));
        [reflexivity | lia]. }
    subst v. repeat first [rewrite Int64.bits_and by lia |
                          rewrite Int64.bits_or by lia |
                          rewrite Int64.bits_not by lia].
    rewrite Hqi. reflexivity.
  - intros i Hi. apply Hhigh. split.
    + rewrite <- HknZ. lia.
    + change Int64.zwordsize with 64. lia.
Qed.

Lemma tnum_step_j_le_progress : forall tv tm z,
  wf_tnum (tv, tm) ->
  Int64.ltu z (Int64.or tv tm) = true ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = false ->
  let p := Int64.and (Int64.and z (Int64.not tv)) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  let v := Int64.or (Int64.and (Int64.and q tm) z)
                    (Int64.and q (Int64.not tm)) in
  let u := Int64.add v (Int64.shl Int64.one (Int64.repr k)) in
  let r := Int64.or (Int64.and u tm) tv in
  Int64.ltu z r = true.
Proof.
  intros tv tm z Hwf Hztmax j Hj p k q v u r.
  pose proof (tnum_step_j_le_pivot tv tm z Hwf Hztmax Hj)
    as (kn & c & HknZ & Hknc & Htmc & Hzc & Hvc & Hones & Hlow & Hhigh).
  subst k.
  fold p in HknZ.
  apply Int64_ltu_msb_iff. exists (Z.of_nat c).
  assert (Hcword : 0 <= Z.of_nat c < Int64.zwordsize).
  { change Int64.zwordsize with 64. lia. }
  split; [exact Hcword |]. split; [exact Hzc |]. split.
  - unfold r.
    rewrite Int64.bits_or by exact Hcword.
    rewrite Int64.bits_and by exact Hcword.
    assert (Huc : Int64.testbit u (Z.of_nat c) = true).
    { unfold u.
      pose proof (Int64_add_shl_one_chain_bits v kn c c
        (proj1 Hknc) (proj2 Hknc) (proj2 Hknc) Hones Hvc) as Hu.
      replace (c <? kn)%nat with false in Hu
        by (symmetry; apply Nat.ltb_ge; lia).
      rewrite Nat.ltb_irrefl, Nat.eqb_refl in Hu.
      rewrite HknZ in Hu. exact Hu. }
    rewrite Huc, Htmc. reflexivity.
  - intros i Hi.
    set (n := Z.to_nat i).
    assert (HnZ : Z.of_nat n = i).
    { subst n. apply Z2Nat.id. lia. }
    assert (Hnc : (c < n)%nat).
    { apply Nat2Z.inj_lt. rewrite HnZ. lia. }
    assert (Hn64 : (n < 64)%nat).
    { apply Nat2Z.inj_lt. rewrite HnZ. change Int64.zwordsize with 64 in Hi.
      lia. }
    assert (Huvi : Int64.testbit u i = Int64.testbit v i).
    { unfold u.
      pose proof (Int64_add_shl_one_chain_bits v kn c n
        (proj1 Hknc) (proj2 Hknc) Hn64 Hones Hvc) as Hu.
      replace (n <? kn)%nat with false in Hu
        by (symmetry; apply Nat.ltb_ge; lia).
      replace (n <? c)%nat with false in Hu
        by (symmetry; apply Nat.ltb_ge; lia).
      replace (n =? c)%nat with false in Hu
        by (symmetry; apply Nat.eqb_neq; lia).
      rewrite HknZ in Hu.
      rewrite HnZ in Hu. exact Hu. }
    assert (Hzji : Int64.testbit z i = Int64.testbit j i).
    { specialize (Hhigh n ltac:(lia)). rewrite HnZ in Hhigh. exact Hhigh. }
    assert (Hqi : Int64.testbit q i = true).
    { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
      rewrite <- HnZ, <- HknZ.
      destruct (Coqlib.zlt (Z.of_nat n) (Z.of_nat kn)); [lia | reflexivity]. }
    rewrite Hzji. unfold r, j, v.
    repeat first [rewrite Int64.bits_and by lia |
                  rewrite Int64.bits_or by lia |
                  rewrite Int64.bits_not by lia].
    rewrite Huvi.
    unfold v. repeat first [rewrite Int64.bits_and by lia |
                            rewrite Int64.bits_or by lia |
                            rewrite Int64.bits_not by lia].
    rewrite Hqi.
    destruct (Int64.testbit tv i), (Int64.testbit tm i),
             (Int64.testbit z i); reflexivity.
Qed.

Lemma tnum_step_j_le_result_shape : forall tv tm z,
  wf_tnum (tv, tm) ->
  Int64.ltu z (Int64.or tv tm) = true ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = false ->
  let p := Int64.and (Int64.and z (Int64.not tv)) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  let v := Int64.or (Int64.and (Int64.and q tm) z)
                    (Int64.and q (Int64.not tm)) in
  let u := Int64.add v (Int64.shl Int64.one (Int64.repr k)) in
  let r := Int64.or (Int64.and u tm) tv in
  exists kn c,
    Z.of_nat kn = k /\
    (kn <= c < 64)%nat /\
    Int64.testbit z (Z.of_nat c) = false /\
    Int64.testbit r (Z.of_nat c) = true /\
    (forall i, 0 <= i < Z.of_nat c ->
       Int64.testbit r i = Int64.testbit tv i) /\
    (forall i, Z.of_nat c < i < Int64.zwordsize ->
       Int64.testbit r i = Int64.testbit z i) /\
    (forall i, (kn <= i < c)%nat ->
       Int64.testbit v (Z.of_nat i) = true) /\
    (forall i, (kn <= i < 64)%nat ->
       Int64.testbit z (Z.of_nat i) = Int64.testbit j (Z.of_nat i)).
Proof.
  intros tv tm z Hwf Hztmax j Hj p k q v u r.
  pose proof (tnum_step_j_le_pivot tv tm z Hwf Hztmax Hj)
    as (kn & c & HknZ & Hknc & Htmc & Hzc & Hvc & Hones & Hlow & Hhigh).
  fold p in HknZ, Hvc, Hones, Hlow.
  fold k in HknZ.
  fold q in Hvc, Hones, Hlow.
  fold v in Hvc, Hones, Hlow.
  exists kn, c.
  split; [exact HknZ |]. split; [exact Hknc |]. split; [exact Hzc |].
  split.
  - unfold r. rewrite Int64.bits_or by (change Int64.zwordsize with 64; lia).
    rewrite Int64.bits_and by (change Int64.zwordsize with 64; lia).
    assert (Huc : Int64.testbit u (Z.of_nat c) = true).
    { unfold u.
      pose proof (Int64_add_shl_one_chain_bits v kn c c
        (proj1 Hknc) (proj2 Hknc) (proj2 Hknc) Hones Hvc) as Hu.
      replace (c <? kn)%nat with false in Hu
        by (symmetry; apply Nat.ltb_ge; lia).
      rewrite Nat.ltb_irrefl, Nat.eqb_refl in Hu.
      rewrite HknZ in Hu. exact Hu. }
    rewrite Huc, Htmc. reflexivity.
  - split.
    + intros i Hi.
      set (n := Z.to_nat i).
      assert (HnZ : Z.of_nat n = i).
      { subst n. apply Z2Nat.id. lia. }
      assert (Hn64 : (n < 64)%nat).
      { apply Nat2Z.inj_lt. rewrite HnZ. change Int64.zwordsize with 64.
        lia. }
      assert (Hnc : (n < c)%nat).
      { apply Nat2Z.inj_lt. rewrite HnZ. lia. }
      assert (Hui : Int64.testbit u i = false).
      { unfold u.
        pose proof (Int64_add_shl_one_chain_bits v kn c n
          (proj1 Hknc) (proj2 Hknc) Hn64 Hones Hvc) as Hu.
        destruct (Nat.lt_ge_cases n kn) as [Hnkn | Hknn].
        - replace (n <? kn)%nat with true in Hu
            by (symmetry; apply Nat.ltb_lt; lia).
          assert (Hvni : Int64.testbit v (Z.of_nat n) = false).
          { apply Hlow. exact Hnkn. }
          rewrite Hvni in Hu. rewrite HknZ in Hu. rewrite HnZ in Hu. exact Hu.
        - replace (n <? kn)%nat with false in Hu
            by (symmetry; apply Nat.ltb_ge; lia).
          replace (n <? c)%nat with true in Hu
            by (symmetry; apply Nat.ltb_lt; lia).
          rewrite HknZ in Hu. rewrite HnZ in Hu. exact Hu. }
      unfold r. rewrite Int64.bits_or by (change Int64.zwordsize with 64; lia).
      rewrite Int64.bits_and by (change Int64.zwordsize with 64; lia).
      rewrite Hui. reflexivity.
    + split.
      * intros i Hi.
        set (n := Z.to_nat i).
        assert (HnZ : Z.of_nat n = i).
        { subst n. apply Z2Nat.id. lia. }
        assert (Hnc : (c < n)%nat).
        { apply Nat2Z.inj_lt. rewrite HnZ. lia. }
        assert (Hn64 : (n < 64)%nat).
        { apply Nat2Z.inj_lt. rewrite HnZ. change Int64.zwordsize with 64 in Hi.
          lia. }
        assert (Huvi : Int64.testbit u i = Int64.testbit v i).
        { unfold u.
          pose proof (Int64_add_shl_one_chain_bits v kn c n
            (proj1 Hknc) (proj2 Hknc) Hn64 Hones Hvc) as Hu.
          replace (n <? kn)%nat with false in Hu
            by (symmetry; apply Nat.ltb_ge; lia).
          replace (n <? c)%nat with false in Hu
            by (symmetry; apply Nat.ltb_ge; lia).
          replace (n =? c)%nat with false in Hu
            by (symmetry; apply Nat.eqb_neq; lia).
          rewrite HknZ in Hu. rewrite HnZ in Hu. exact Hu. }
        assert (Hzji : Int64.testbit z i = Int64.testbit j i).
        { specialize (Hhigh n ltac:(lia)). rewrite HnZ in Hhigh. exact Hhigh. }
        assert (Hqi : Int64.testbit q i = true).
        { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
          rewrite <- HnZ, <- HknZ.
          destruct (Coqlib.zlt (Z.of_nat n) (Z.of_nat kn));
            [lia | reflexivity]. }
        symmetry. rewrite Hzji. unfold r, j.
        repeat first [rewrite Int64.bits_and by lia |
                      rewrite Int64.bits_or by lia |
                      rewrite Int64.bits_not by lia].
        rewrite Huvi. unfold v.
        repeat first [rewrite Int64.bits_and by lia |
                      rewrite Int64.bits_or by lia |
                      rewrite Int64.bits_not by lia].
        rewrite Hqi.
        destruct (Int64.testbit tv i), (Int64.testbit tm i),
                 (Int64.testbit z i); reflexivity.
      * split; assumption.
Qed.

Lemma tnum_step_j_le_minimal : forall tv tm z x,
  wf_tnum (tv, tm) ->
  mem_tnum x (tv, tm) ->
  Int64.ltu z x = true ->
  Int64.ltu z (Int64.or tv tm) = true ->
  let j := Int64.or tv (Int64.and z tm) in
  Int64.ltu z j = false ->
  let p := Int64.and (Int64.and z (Int64.not tv)) (Int64.not tm) in
  let k := Int64.size p in
  let q := Int64.shl Int64.mone (Int64.repr k) in
  let v := Int64.or (Int64.and (Int64.and q tm) z)
                    (Int64.and q (Int64.not tm)) in
  let u := Int64.add v (Int64.shl Int64.one (Int64.repr k)) in
  let r := Int64.or (Int64.and u tm) tv in
  Int64.unsigned r <= Int64.unsigned x.
Proof.
  intros tv tm z x Hwf Hmem Hzx Hztmax j Hj p k q v u r.
  pose proof (tnum_step_j_le_result_shape tv tm z Hwf Hztmax Hj)
    as (kn & c & HknZ & Hknc & Hzc & Hrc & Hbelow & Habove & Hones & Hhigh).
  fold p in HknZ. fold k in HknZ.
  assert (HknP : Z.of_nat kn = Int64.size p) by exact HknZ.
  pose proof (proj1 (Int64_ltu_msb_iff z x) Hzx)
    as (d & Hd & Hzd & Hxd & Hhigher_zx).
  set (dn := Z.to_nat d).
  assert (HdnZ : Z.of_nat dn = d).
  { subst dn. apply Z2Nat.id. lia. }
  assert (Hdn64 : (dn < 64)%nat).
  { apply Nat2Z.inj_lt. rewrite HdnZ. change Int64.zwordsize with 64 in Hd.
    lia. }
  assert (Hcdn : (c <= dn)%nat).
  { destruct (Nat.lt_ge_cases dn c) as [Hdnc | Hcdn]; auto.
    destruct (Nat.lt_ge_cases dn kn) as [Hdnkn | Hkndn].
    - assert (Hknpos : (0 < kn)%nat) by lia.
      set (h := (kn - 1)%nat).
      assert (Hhtop : Int64.testbit p (Z.of_nat h) = true).
      { destruct (Int64.bits_size_1 p) as [Hpzero | Htop].
        - rewrite Hpzero, Int64.size_zero in HknP. lia.
        - replace (Z.pred (Int64.size p)) with (Z.of_nat h) in Htop.
          + exact Htop.
          + subst h. rewrite <- HknP. lia. }
      assert (Hzh : Int64.testbit z (Z.of_nat h) = true /\
                    Int64.testbit tv (Z.of_nat h) = false /\
                    Int64.testbit tm (Z.of_nat h) = false).
      { unfold p in Hhtop.
        repeat first [rewrite Int64.bits_and in Hhtop by
                        (change Int64.zwordsize with 64; lia) |
                      rewrite Int64.bits_not in Hhtop by
                        (change Int64.zwordsize with 64; lia)].
        destruct (Int64.testbit z (Z.of_nat h)),
                 (Int64.testbit tv (Z.of_nat h)),
                 (Int64.testbit tm (Z.of_nat h)); simpl in Hhtop;
          try discriminate; repeat split; reflexivity. }
      destruct Hzh as (Hzh & Htvh & Htmh).
      assert (Hxh : Int64.testbit x (Z.of_nat h) = false).
      { unfold mem_tnum in Hmem; cbn [fst snd] in Hmem.
        assert (Hmembit := f_equal
          (fun w => Int64.testbit w (Z.of_nat h)) Hmem).
        cbn beta in Hmembit.
        rewrite Int64.bits_and in Hmembit by
          (change Int64.zwordsize with 64; lia).
        rewrite Int64.bits_not in Hmembit by
          (change Int64.zwordsize with 64; lia).
        rewrite Htvh, Htmh in Hmembit.
        destruct (Int64.testbit x (Z.of_nat h)); simpl in *; congruence. }
      destruct (Nat.eq_dec h dn) as [Heq | Hneq].
      + assert (Hhd : Z.of_nat h = d) by (rewrite Heq, HdnZ; reflexivity).
        rewrite Hhd in Hzh. congruence.
      + assert (Hdh : d < Z.of_nat h).
        { rewrite <- HdnZ. apply Nat2Z.inj_lt. unfold h. lia. }
        specialize (Hhigher_zx (Z.of_nat h) ltac:(
          change Int64.zwordsize with 64; lia)).
        rewrite Hzh, Hxh in Hhigher_zx. discriminate.
    - assert (Hvd : Int64.testbit v d = true).
      { specialize (Hones dn ltac:(lia)). rewrite HdnZ in Hones. exact Hones. }
      assert (Hzjd : Int64.testbit z d = Int64.testbit j d).
      { specialize (Hhigh dn ltac:(lia)). rewrite HdnZ in Hhigh. exact Hhigh. }
      assert (Hqd : Int64.testbit q d = true).
      { subst q. rewrite Int64_shl_mone_repr_bits; try lia.
        rewrite <- HdnZ, <- HknZ.
        destruct (Coqlib.zlt (Z.of_nat dn) (Z.of_nat kn));
          [lia | reflexivity]. }
      unfold mem_tnum in Hmem; cbn [fst snd] in Hmem.
      assert (Hmembit := f_equal (fun w => Int64.testbit w d) Hmem).
      cbn beta in Hmembit.
      rewrite Int64.bits_and in Hmembit by lia.
      rewrite Int64.bits_not in Hmembit by lia.
      unfold v, j in *.
      repeat first [rewrite Int64.bits_and in Hvd by lia |
                    rewrite Int64.bits_or in Hvd by lia |
                    rewrite Int64.bits_not in Hvd by lia |
                    rewrite Int64.bits_and in Hzjd by lia |
                    rewrite Int64.bits_or in Hzjd by lia].
      rewrite Hqd, Hzd, Hxd in *.
      destruct (Int64.testbit tv d), (Int64.testbit tm d);
        simpl in *; congruence. }
  destruct (Nat.eq_dec c dn) as [Hcdn_eq | Hcdn_neq].
  - assert (Hd_eq : d = Z.of_nat c).
    { rewrite <- HdnZ. f_equal. symmetry. exact Hcdn_eq. }
    apply Zbits.Ztestbit_le.
    + apply Int64.unsigned_range_2.
    + intros i Hi Hri.
      change (Int64.testbit r i = true) in Hri.
      change (Int64.testbit x i = true).
      destruct (Coqlib.zlt i (Z.of_nat c)) as [Hic | Hci].
      * rewrite Hbelow in Hri by lia.
        unfold mem_tnum in Hmem; cbn [fst snd] in Hmem.
        assert (Hmembit := f_equal (fun w => Int64.testbit w i) Hmem).
        cbn beta in Hmembit.
        rewrite Int64.bits_and in Hmembit by
          (change Int64.zwordsize with 64; lia).
        rewrite Int64.bits_not in Hmembit by
          (change Int64.zwordsize with 64; lia).
        rewrite Hri in Hmembit.
        destruct (Int64.testbit x i), (Int64.testbit tm i);
          simpl in *; congruence.
      * destruct (Coqlib.zeq i (Z.of_nat c)) as [Heq | Hneq].
        -- subst i. rewrite <- Hd_eq. exact Hxd.
        -- destruct (Coqlib.zlt i Int64.zwordsize) as [Hiword | Hiabove].
           ++ assert (Hrzi : Int64.testbit r i = Int64.testbit z i).
              { apply Habove. lia. }
              rewrite Hrzi in Hri.
              specialize (Hhigher_zx i ltac:(lia)). congruence.
           ++ rewrite Int64.bits_above in Hri by lia. discriminate.
  - assert (Hcdlt : (c < dn)%nat) by lia.
    assert (HcdZ : Z.of_nat c < d).
    { rewrite <- HdnZ. apply Nat2Z.inj_lt. exact Hcdlt. }
    assert (Hlt_rx : Int64.ltu r x = true).
    { apply Int64_ltu_msb_iff. exists d.
      split; [exact Hd |]. split.
      - assert (Hrzd : Int64.testbit r d = Int64.testbit z d).
        { apply Habove. lia. }
        rewrite Hrzd. exact Hzd.
      - split; [exact Hxd |]. intros i Hi.
        assert (Hrzi : Int64.testbit r i = Int64.testbit z i).
        { apply Habove. lia. }
        rewrite Hrzi.
        apply Hhigher_zx. exact Hi. }
    apply Int64.ltu_inv in Hlt_rx. lia.
Qed.

(** Full next-element specification for [tnum_step_legacy] in its non-boundary
    domain: the result is represented by [t], is strictly greater than [z],
    and is no greater than any other represented value strictly above [z]. *)
Theorem tnum_step_legacy_next_correct : forall t z,
  wf_tnum t ->
  Int64.ltu z (fst t) = false ->
  Int64.ltu z (Int64.or (fst t) (snd t)) = true ->
  mem_tnum (tnum_step_legacy t z) t /\
  Int64.ltu z (tnum_step_legacy t z) = true /\
  (forall x,
    mem_tnum x t ->
    Int64.ltu z x = true ->
    Int64.unsigned (tnum_step_legacy t z) <= Int64.unsigned x).
Proof.
  intros [tv tm] z Hwf Hmin Hmax.
  cbn [fst snd] in Hmin, Hmax.
  split.
  - apply tnum_step_legacy_sound. exact Hwf.
  - unfold tnum_step_legacy; cbn [fst snd].
    rewrite Hmax. cbn. rewrite Hmin.
    set (j := Int64.or tv (Int64.and z tm)).
    destruct (Int64.ltu z j) eqn:Hj; split.
    + apply tnum_step_j_gt_progress; assumption.
    + intros x Hmem Hzx.
      apply tnum_step_j_gt_minimal; assumption.
    + apply tnum_step_j_le_progress; assumption.
    + intros x Hmem Hzx.
      apply tnum_step_j_le_minimal; assumption.
Qed.

(** Bit-order proof of the Linux successor algorithm. *)

Local Lemma tnum_step_ltu_iff : forall x y,
  Int64.ltu x y = true <-> Int64.unsigned x < Int64.unsigned y.
Proof.
  intros x y. unfold Int64.ltu.
  destruct (Coqlib.zlt _ _); split; intros; auto; congruence.
Qed.

Local Lemma tnum_step_inc_skip : forall d m x i,
  0 <= i < Int64.zwordsize ->
  Int64.testbit d i = false ->
  (forall j, i < j < Int64.zwordsize ->
     Int64.testbit d j = Int64.testbit x j) ->
  Int64.and x m = x ->
  Int64.size (Int64.and d (Int64.not m)) <= i.
Proof.
  intros d m x i Hi Hd Habove Hsub.
  apply Int64.bits_size_3; [lia |].
  intros j Hj.
  rewrite Int64.bits_and, Int64.bits_not by lia.
  destruct (Z.eq_dec i j) as [<- | Hne]; [now rewrite Hd |].
  rewrite (Habove j) by lia.
  pose proof (f_equal (fun y => Int64.testbit y j) Hsub) as Hbit.
  cbn beta in Hbit. rewrite Int64.bits_and in Hbit by lia.
  destruct (Int64.testbit x j), (Int64.testbit m j); simpl in *; congruence.
Qed.

Local Lemma tnum_step_inc_spec : forall d m,
  Int64.ltu d m = true ->
  let r := tnum_step_inc d m in
  Int64.and r m = r /\ Int64.ltu d r = true /\
  forall x, Int64.and x m = x -> Int64.ltu d x = true ->
    Int64.unsigned r <= Int64.unsigned x.
Proof.
  intros d m Hdm r.
  set (p := Int64.and d (Int64.not m)).
  set (k := Int64.size p).
  set (filled := Int64.or (Int64.or d (Int64.repr (Z.ones k))) (Int64.not m)).
  set (inc := Int64.add filled Int64.one).
  assert (Hr : r = Int64.and inc m) by reflexivity.
  assert (Hk : 0 <= k) by (subst k; pose proof (Int64.size_range p); lia).
  assert (Hfill : forall i, 0 <= i < Int64.zwordsize ->
    Int64.testbit filled i =
      ((Int64.testbit d i || (i <? k)) || negb (Int64.testbit m i))%bool).
  { intros i Hi. subst filled.
    rewrite !Int64.bits_or, Int64.bits_not, Int64.testbit_repr by lia.
    destruct (i <? k) eqn:Hik.
    - apply Z.ltb_lt in Hik. rewrite Z.ones_spec_low by lia. reflexivity.
    - apply Z.ltb_ge in Hik. rewrite Z.ones_spec_high by lia. reflexivity. }
  assert (Hsubr : Int64.and r m = r).
  { rewrite Hr, Int64.and_assoc, Int64.and_idem. reflexivity. }
  apply Int64_ltu_msb_iff in Hdm.
  destruct Hdm as (h & Hh & Hdh & Hmh & Hhigh).
  assert (Hkh : k <= h).
  { apply (tnum_step_inc_skip d m m h); auto using Int64.and_idem. }
  assert (Hzero : Int64.testbit filled h = false).
  { rewrite Hfill, Hdh, Hmh by lia.
    assert (E : (h <? k) = false) by (apply Z.ltb_ge; lia).
    now rewrite E. }
  set (is_zero := fun n : nat => negb (Int64.testbit filled (Z.of_nat n))).
  assert (Hzero_h : is_zero (Z.to_nat h) = true).
  { subst is_zero. cbn beta. rewrite Z2Nat.id, Hzero by lia. reflexivity. }
  destruct (first_true_up_to_exists is_zero (Z.to_nat h) Hzero_h)
    as (c & Hch & Hzero_c & Hones).
  set (pivot := Z.of_nat c).
  assert (Hpivot : 0 <= pivot < Int64.zwordsize) by (subst pivot; lia).
  change (negb (Int64.testbit filled pivot) = true) in Hzero_c.
  apply negb_true_iff in Hzero_c.
  assert (Hpivot_bits : Int64.testbit d pivot = false /\ k <= pivot /\
                         Int64.testbit m pivot = true).
  { rewrite Hfill in Hzero_c by lia.
    apply orb_false_iff in Hzero_c as [Hleft Hm].
    apply orb_false_iff in Hleft as [Hd Hlt].
    apply Z.ltb_ge in Hlt. apply negb_false_iff in Hm. auto. }
  destruct Hpivot_bits as (Hdp & Hkp & Hmp).
  assert (Hinc : forall i, 0 <= i < Int64.zwordsize ->
    Int64.testbit inc i =
    if i <? pivot then false else if i =? pivot then true else Int64.testbit filled i).
  { intros i Hi. unfold inc.
    replace i with (Z.of_nat (Z.to_nat i)) at 1 by lia.
    pose proof (Int64_add_shl_one_chain_bits filled 0 c (Z.to_nat i)) as Hchain.
    change Int64.zwordsize with 64 in Hi, Hpivot.
    specialize (Hchain ltac:(lia) ltac:(lia) ltac:(lia)).
    specialize (Hchain ltac:(intros n Hn;
      specialize (Hones n ltac:(lia));
      change (negb (Int64.testbit filled (Z.of_nat n)) = false) in Hones;
      now apply negb_false_iff in Hones) Hzero_c).
    change (Int64.shl Int64.one (Int64.repr (Z.of_nat 0))) with Int64.one in Hchain.
    rewrite Hchain.
    replace (Nat.ltb (Z.to_nat i) 0) with false by
      (symmetry; apply Nat.ltb_ge; lia).
    assert (Elt : Nat.ltb (Z.to_nat i) c = (i <? pivot)).
    { symmetry. destruct (Nat.ltb (Z.to_nat i) c) eqn:E.
      - apply Nat.ltb_lt in E. apply Z.ltb_lt. subst pivot. lia.
      - apply Nat.ltb_ge in E. apply Z.ltb_ge. subst pivot. lia. }
    assert (Eeq : Nat.eqb (Z.to_nat i) c = (i =? pivot)).
    { symmetry. destruct (Nat.eqb (Z.to_nat i) c) eqn:E.
      - apply Nat.eqb_eq in E. apply Z.eqb_eq. subst pivot. lia.
      - apply Nat.eqb_neq in E. apply Z.eqb_neq. subst pivot. lia. }
    rewrite Elt, Eeq, !Z2Nat.id by lia. reflexivity. }
  assert (Hrlow : forall i, 0 <= i < pivot -> Int64.testbit r i = false).
  { intros i Hi. rewrite Hr, Int64.bits_and, Hinc by lia.
    destruct (i <? pivot) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia]. }
  assert (Hrp : Int64.testbit r pivot = true).
  { rewrite Hr, Int64.bits_and, Hinc, Hmp, Z.ltb_irrefl, Z.eqb_refl by lia.
    reflexivity. }
  assert (Hrhigh : forall i, pivot < i < Int64.zwordsize ->
    Int64.testbit r i = Int64.testbit d i).
  { intros i Hi.
    assert (Hpi : Int64.testbit p i = false) by (apply Int64.bits_size_2; lia).
    subst p. rewrite Int64.bits_and, Int64.bits_not in Hpi by lia.
    rewrite Hr, Int64.bits_and, Hinc by lia.
    destruct (i <? pivot) eqn:E; [apply Z.ltb_lt in E; lia |].
    destruct (i =? pivot) eqn:F; [apply Z.eqb_eq in F; lia |].
    rewrite Hfill by lia.
    destruct (i <? k) eqn:G; [apply Z.ltb_lt in G; lia |].
    destruct (Int64.testbit d i), (Int64.testbit m i); simpl in *; congruence. }
  split; [exact Hsubr |]. split.
  - apply Int64_ltu_msb_iff. exists pivot.
    split; [exact Hpivot |]. split; [exact Hdp |]. split; [exact Hrp |].
    intros i Hi. symmetry. apply Hrhigh. exact Hi.
  - intros x Hsub Hdx.
    apply Int64_ltu_msb_iff in Hdx.
    destruct Hdx as (q & Hq & Hdq & Hxq & Habove).
    assert (Hkq : k <= q) by (apply (tnum_step_inc_skip d m x q); assumption).
    assert (Hmq : Int64.testbit m q = true).
    { pose proof (f_equal (fun y => Int64.testbit y q) Hsub) as Hbit.
      cbn beta in Hbit. rewrite Int64.bits_and, Hxq in Hbit by lia.
      exact Hbit. }
    assert (Hpq : pivot <= q).
    { destruct (Z_lt_ge_dec q pivot) as [Hlt | Hge]; [exfalso | lia].
      assert (Hlow : (Z.to_nat q < c)%nat) by (subst pivot; lia).
      specialize (Hones (Z.to_nat q) Hlow).
      subst is_zero. cbn beta in Hones. rewrite Z2Nat.id in Hones by lia.
      rewrite Hfill, Hmq, Hdq in Hones by lia.
      destruct (q <? k) eqn:E; [apply Z.ltb_lt in E; lia | discriminate]. }
    destruct (Z.eq_dec q pivot) as [-> | Hneq].
    + apply Zbits.Ztestbit_le.
      * apply Int64.unsigned_range_2.
      * intros i Hi Hrbit.
        change (Int64.testbit r i = true) in Hrbit.
        change (Int64.testbit x i = true).
        destruct (Z_lt_ge_dec i Int64.zwordsize).
        2:{ rewrite Int64.bits_above in Hrbit by lia. discriminate. }
        destruct (Z.lt_trichotomy i pivot) as [Hlt | [-> | Hgt]].
        -- rewrite Hrlow in Hrbit by lia. discriminate.
        -- exact Hxq.
        -- rewrite Hrhigh in Hrbit by lia. rewrite <- Habove by lia. exact Hrbit.
    + apply Z.lt_le_incl, tnum_step_ltu_iff, Int64_ltu_msb_iff.
      exists q. split; [exact Hq |]. split; [|split; [exact Hxq |]].
      * rewrite Hrhigh by lia. exact Hdq.
      * intros i Hi. rewrite Hrhigh, Habove by lia. reflexivity.
Qed.

Local Lemma tnum_member_from_submask : forall v m x,
  wf_tnum (v, m) -> mem_tnum (Int64.or v (Int64.and x m)) (v, m).
Proof.
  intros v m x Hwf.
  unfold wf_tnum in Hwf. unfold mem_tnum. cbn [fst snd] in *.
  apply Int64.same_bits_eq. intros i Hi.
  pose proof (f_equal (fun y => Int64.testbit y i) Hwf) as Hbit.
  cbn beta in Hbit. rewrite Int64.bits_and, Int64.bits_zero in Hbit by lia.
  rewrite !Int64.bits_and, Int64.bits_or, Int64.bits_and, Int64.bits_not by lia.
  destruct (Int64.testbit v i), (Int64.testbit m i), (Int64.testbit x i);
    simpl in *; congruence.
Qed.

Theorem tnum_step_sound : forall t z,
  wf_tnum t -> mem_tnum (tnum_step t z) t.
Proof.
  intros [v m] z Hwf. unfold tnum_step.
  destruct (negb (Int64.ltu z (Int64.or v m))).
  - rewrite <- (Int64.and_idem m) at 1.
    apply tnum_member_from_submask. exact Hwf.
  - destruct (Int64.ltu z v).
    + rewrite <- (Int64.or_zero v) at 1.
      rewrite <- (Int64.and_zero_l m) at 1.
      apply tnum_member_from_submask. exact Hwf.
    + unfold tnum_step_inc. apply tnum_member_from_submask. exact Hwf.
Qed.

Local Lemma tnum_unsigned_or_disjoint : forall v m,
  Int64.and v m = Int64.zero ->
  Int64.unsigned (Int64.or v m) = Int64.unsigned v + Int64.unsigned m.
Proof.
  intros v m Hdisjoint.
  apply (f_equal Int64.unsigned) in Hdisjoint.
  rewrite <- Zland_and, Int64.unsigned_zero in Hdisjoint.
  rewrite <- Zlor_or, <- Z.add_lor_land, Hdisjoint. lia.
Qed.

Theorem tnum_step_next_correct : forall t z,
  wf_tnum t ->
  Int64.ltu z (fst t) = false ->
  Int64.ltu z (Int64.or (fst t) (snd t)) = true ->
  mem_tnum (tnum_step t z) t /\
  Int64.ltu z (tnum_step t z) = true /\
  (forall x, mem_tnum x t -> Int64.ltu z x = true ->
     Int64.unsigned (tnum_step t z) <= Int64.unsigned x).
Proof.
  intros [v m] z Hwf Hmin Hmax. cbn [fst snd] in Hmin, Hmax.
  split; [now apply tnum_step_sound |].
  unfold tnum_step. rewrite Hmax. cbn [negb]. rewrite Hmin.
  pose proof Hwf as Hvm. change (Int64.and v m = Int64.zero) in Hvm.
  apply tnum_step_ltu_iff in Hmax.
  rewrite tnum_unsigned_or_disjoint in Hmax by exact Hvm.
  assert (Hvz : Int64.unsigned v <= Int64.unsigned z).
  { unfold Int64.ltu in Hmin. destruct (Coqlib.zlt _ _); congruence || lia. }
  set (d := Int64.sub z v).
  assert (Hd : Int64.unsigned d = Int64.unsigned z - Int64.unsigned v).
  { subst d. unfold Int64.sub. apply Int64.unsigned_repr.
    pose proof (Int64.unsigned_range_2 z).
    pose proof (Int64.unsigned_range_2 v). lia. }
  assert (Hdm : Int64.ltu d m = true) by (apply tnum_step_ltu_iff; lia).
  destruct (tnum_step_inc_spec d m Hdm) as (Hsub & Hdr & Hleast).
  set (r := tnum_step_inc d m) in *.
  assert (Hvr : Int64.and v r = Int64.zero).
  { rewrite <- Hsub at 1. rewrite (Int64.and_commut r m).
    rewrite <- Int64.and_assoc, Hvm, Int64.and_zero_l. reflexivity. }
  rewrite tnum_step_ltu_iff, (tnum_unsigned_or_disjoint v r Hvr).
  split.
  - apply tnum_step_ltu_iff in Hdr. lia.
  - intros x Hmem Hzx.
    change (Int64.and x (Int64.not m) = v) in Hmem.
    set (xm := Int64.and x m).
    assert (Hx : Int64.or v xm = x).
    { subst xm. rewrite <- Hmem, <- Int64.and_or_distrib, Int64.or_commut.
      rewrite Int64.or_not_self, Int64.and_mone. reflexivity. }
    assert (Hvxm : Int64.and v xm = Int64.zero).
    { subst xm. rewrite (Int64.and_commut x m), <- Int64.and_assoc, Hvm.
      apply Int64.and_zero_l. }
    apply tnum_step_ltu_iff in Hzx.
    rewrite <- Hx, (tnum_unsigned_or_disjoint v xm Hvxm) in Hzx |- *.
    assert (Hsubxm : Int64.and xm m = xm).
    { subst xm. rewrite Int64.and_assoc, Int64.and_idem. reflexivity. }
    assert (Hdx : Int64.ltu d xm = true).
    { apply tnum_step_ltu_iff. lia. }
    specialize (Hleast xm Hsubxm Hdx). lia.
Qed.

Theorem tnum_step_legacy_eq : forall t z,
  wf_tnum t -> tnum_step t z = tnum_step_legacy t z.
Proof.
  intros [v m] z Hwf.
  destruct (Int64.ltu z (Int64.or v m)) eqn:Hmax.
  2:{ unfold tnum_step, tnum_step_legacy. cbn [fst snd]. now rewrite Hmax. }
  destruct (Int64.ltu z v) eqn:Hmin.
  - unfold tnum_step, tnum_step_legacy. cbn [fst snd].
    rewrite Hmax. cbn [negb]. now rewrite Hmin.
  - destruct (tnum_step_next_correct (v,m) z Hwf Hmin Hmax)
      as (Hmember & Hnext & Hleast).
    destruct (tnum_step_legacy_next_correct (v,m) z Hwf Hmin Hmax)
      as (Hmember_old & Hnext_old & Hleast_old).
    specialize (Hleast _ Hmember_old Hnext_old).
    specialize (Hleast_old _ Hmember Hnext).
    rewrite <- (Int64.repr_unsigned (tnum_step (v,m) z)).
    rewrite <- (Int64.repr_unsigned (tnum_step_legacy (v,m) z)).
    f_equal. lia.
Qed.

Lemma tnum_add_eq : forall a b,
    tnum_add a b =
      of_tnumZ (tnumZ.tnum_add (to_tnumZ a) (to_tnumZ b)).
Proof.
  unfold tnum_add, tnumZ.tnum_add.
  unfold of_tnumZ.
  simpl. intros.
  f_equal.
  - apply Int64.same_bits_eq.
    intros.
    rewrite Int64.testbit_repr by auto.
    rewrite Int64.bits_and by auto.
    rewrite testbit_add by auto.
    rewrite Z.land_spec.
    f_equal.
    rewrite! Int64.bits_not by auto.
    rewrite Z.lnot_spec by tauto.
    f_equal.
    rewrite! Int64.bits_or by auto.
    rewrite Z.lor_spec by tauto.
    rewrite! Int64.bits_xor by auto.
    rewrite Z.lxor_spec by tauto.
    rewrite Z.lor_spec.
    f_equal.
    f_equal.
    +
      rewrite! testbit_add by auto.
      apply Z_testbit_mod with (n:= Int64.zwordsize);auto.
      unfold Int64.add.
      rewrite! Int64.unsigned_repr_eq.
      change Int64.modulus with (2^Int64.zwordsize).
      change (Int64.zwordsize) with 64.
      lia.
    + rewrite! testbit_add by auto.
      reflexivity.
  - apply Int64.same_bits_eq.
    intros.
    rewrite Int64.testbit_repr by auto.
    rewrite Int64.bits_or by auto.
    rewrite Z.lor_spec.
    rewrite Int64.bits_xor by auto.
    rewrite Z.lxor_spec.
    rewrite Int64.bits_or by auto.
    rewrite Z.lor_spec.
    f_equal.
    f_equal.
    rewrite! testbit_add by auto.
    apply Z_testbit_mod with (n:= Int64.zwordsize);auto.
    unfold Int64.add.
    rewrite! Int64.unsigned_repr_eq.
    change Int64.modulus with (2^Int64.zwordsize).
    change (Int64.zwordsize) with 64.
    lia.
    rewrite! testbit_add by auto.
    reflexivity.
Qed.

Lemma tnum_sub_eq : forall a b,
    tnum_sub a b =
      of_tnumZ (tnumZ.tnum_sub (to_tnumZ a) (to_tnumZ b)).
Proof.
  unfold tnum_sub, tnumZ.tnum_sub. unfold of_tnumZ.
  simpl. intros. f_equal.
  - apply Int64.same_bits_eq.
    intros.
    rewrite Int64.testbit_repr by auto.
    rewrite Int64.bits_and by auto.
    rewrite testbit_sub by auto.
    rewrite Z.land_spec.
    f_equal.
    rewrite! Int64.bits_not by auto.
    rewrite Z.lnot_spec by tauto.
    f_equal.
    rewrite! Int64.bits_or by auto.
    rewrite Z.lor_spec by tauto.
    rewrite! Int64.bits_xor by auto.
    rewrite Z.lxor_spec by tauto.
    rewrite Z.lor_spec.
    f_equal.
    f_equal.
    + rewrite! testbit_add by auto.
      apply Z_testbit_mod with (n:= Int64.zwordsize);auto.
      unfold Int64.sub.
      rewrite! Int64.unsigned_repr_eq.
      change Int64.modulus with (2^Int64.zwordsize).
      change (Int64.zwordsize) with 64.
      lia.
    + rewrite! testbit_sub by auto.
      rewrite Int64.unsigned_sub_borrow.
      unfold Int64.sub_borrow.
      destruct (Coqlib.zlt (Int64.unsigned (fst a) - Int64.unsigned (fst b) - Int64.unsigned Int64.zero) 0).
      * rewrite Int64.unsigned_one; rewrite Z.mul_1_l.
        rewrite <- Z.add_opp_r.
        rewrite <- Z.add_assoc.
        rewrite (Z.add_comm Int64.modulus).
        rewrite Z.add_assoc.
        change Int64.modulus with (2^Int64.zwordsize).
        rewrite <- testbit_pow2 with (n := Int64.zwordsize);auto.
      * rewrite Int64.unsigned_zero. simpl.
        rewrite Z.add_0_r. reflexivity.
  - apply Int64.same_bits_eq.
    intros.
    rewrite Int64.testbit_repr by auto.
    rewrite Int64.bits_or by auto.
    rewrite Z.lor_spec.
    rewrite Int64.bits_xor by auto.
    rewrite Z.lxor_spec.
    rewrite Int64.bits_or by auto.
    rewrite Z.lor_spec.
    f_equal.
    f_equal.
    + rewrite! testbit_add by auto.
      apply Z_testbit_mod with (n:= Int64.zwordsize);auto.
      unfold Int64.sub.
      rewrite! Int64.unsigned_repr_eq.
      change Int64.modulus with (2^Int64.zwordsize).
      change (Int64.zwordsize) with 64.
      lia.
    + rewrite! testbit_sub by auto.
      rewrite Int64.unsigned_sub_borrow.
      unfold Int64.sub_borrow.
      destruct (Coqlib.zlt (Int64.unsigned (fst a) - Int64.unsigned (fst b) - Int64.unsigned Int64.zero) 0).
      * rewrite Int64.unsigned_one; rewrite Z.mul_1_l.
        rewrite <- Z.add_opp_r.
        rewrite <- Z.add_assoc.
        rewrite (Z.add_comm Int64.modulus).
        rewrite Z.add_assoc.
        change Int64.modulus with (2^Int64.zwordsize).
        rewrite <- testbit_pow2 with (n := Int64.zwordsize);auto.
      * rewrite Int64.unsigned_zero. simpl.
        rewrite Z.add_0_r. reflexivity.
Qed.

Lemma Int64_repr_mod : forall x y,
  x mod Int64.modulus = y mod Int64.modulus ->
  Int64.repr x = Int64.repr y.
Proof.
  intros.
  apply Int64.eqm_samerepr.
  apply Int64.eqm_same_bits.
  intros. apply (Z_testbit_mod 64).
  apply H0. apply H.
Qed.

Lemma tnum_union_eq : forall a b,
    tnum_union a b =
      of_tnumZ (tnumZ.tnum_union (to_tnumZ a) (to_tnumZ b)).
Proof.
  intros [a_v a_m] [b_v b_m].
  unfold tnum_union, tnumZ.tnum_union, to_tnumZ, of_tnumZ.
  simpl.
  f_equal; apply Int64.same_bits_eq; intros n Hn;
    rewrite Int64.testbit_repr by auto;
    repeat rewrite Int64.bits_and by auto;
    repeat rewrite Int64.bits_not by auto;
    repeat rewrite Int64.bits_or by auto;
    repeat rewrite Int64.bits_xor by auto;
    repeat rewrite Z.land_spec;
    repeat rewrite Z.lnot_spec by lia;
    repeat rewrite Z.lor_spec;
    repeat rewrite Z.lxor_spec;
    reflexivity.
Qed.

(*
  Old multiplication correspondence proof.  It splits the concrete value and
  uncertainty into separate accumulators, so it does not state the invariant
  used by the new union-based long multiplication.

Lemma tnum_mul_rec_eq : forall n a b acc_m,
    0 <= Z.of_nat n <= 64 ->
    tnum_mul_rec n a b acc_m =
      of_tnumZ (tnumZ.tnum_mul_rec n (to_tnumZ a) (to_tnumZ b) (to_tnumZ acc_m)).
Proof.
  intros n. induction n as [| n' IHn'].
  - intros. simpl. rewrite tnum_tnumZ_id. reflexivity.
  - intros. unfold tnum_mul_rec; fold tnum_mul_rec.
    unfold tnumZ.tnum_mul_rec; fold tnumZ.tnum_mul_rec.
    rewrite IHn'.
    2:{ lia. }
    unfold of_tnumZ. simpl.
    assert (Hmod_eq: forall f,
      mod_pair
      (tnumZ.tnum_mul_rec n' (mod_pair (tnumZ.tnum_rshift (to_tnumZ a) 1) (2^64))
      (mod_pair (tnumZ.tnum_lshift (to_tnumZ b) 1) (2^64))
      (mod_pair f (2^64))) (2^64) =
      mod_pair
      (tnumZ.tnum_mul_rec n' (tnumZ.tnum_rshift (to_tnumZ a) 1)
      (tnumZ.tnum_lshift (to_tnumZ b) 1)
      f) (2^64)
    ).
    { intros.
      pose proof tnum_rshift1_range.
      apply tnum_mul_rec_mod_eq;
      lia + (apply H0; unfold to_tnumZ; simpl; apply Int64.unsigned_range). }
    f_equal.
    + rewrite tnum_shiftl_eq, tnum_shiftr_eq.
      rewrite !tnumZ_tnum_id_eq.
      rewrite !to_tnumZ_ifelse.
      assert (Hcond: forall x, Int64.eq (Int64.and x Int64.one) Int64.one
              = (Z.land (Int64.unsigned x) 1 =? 1)).
      { intros. unfold Int64.eq. rewrite <- Zland_and. rewrite Int64.unsigned_one.
        destruct (Z.eqb_spec (Z.land (Int64.unsigned x) 1) 1) as [E|E].
        - rewrite E. reflexivity.
        - apply Coqlib.zeq_false. apply E. }
      rewrite !Hcond; clear Hcond.
      destruct (Z.land (Int64.unsigned (fst a)) 1 =? 1).
      { rewrite tnum_add_eq.
        rewrite tnumZ_tnum_id_eq.
        change (to_tnumZ (Int64.zero, snd b)) with (0, Int64.unsigned (snd b)).
        apply Int64_repr_mod.
        specialize (Hmod_eq (tnumZ.tnum_add (to_tnumZ acc_m) (0, Int64.unsigned (snd b)))).
        injection Hmod_eq as Hmod_eq1 Hmod_eq2.
        apply Hmod_eq1. }
      destruct (Z.land (Int64.unsigned (snd a)) 1 =? 1).
      { rewrite tnum_add_eq.
        rewrite tnumZ_tnum_id_eq.
        change (to_tnumZ (Int64.zero, Int64.or (fst b) (snd b)))
        with (0, Int64.unsigned (Int64.or (fst b) (snd b))).
        rewrite Zlor_or.
        apply Int64_repr_mod.
        specialize (Hmod_eq (tnumZ.tnum_add (to_tnumZ acc_m) (0, Int64.unsigned (Int64.or (fst b) (snd b))))).
        injection Hmod_eq as Hmod_eq1 Hmod_eq2.
        apply Hmod_eq1. }
      apply Int64_repr_mod.
      assert (to_tnumZ acc_m = mod_pair (to_tnumZ acc_m) (2^64)).
      { unfold to_tnumZ. unfold mod_pair. simpl.
        f_equal; rewrite Z.mod_small; reflexivity + apply Int64.unsigned_range. }
      rewrite H0 at 1; clear H0.
      specialize (Hmod_eq (to_tnumZ acc_m)).
      injection Hmod_eq as Hmod_eq1 Hmod_eq2.
      apply Hmod_eq1.
    + rewrite tnum_shiftl_eq, tnum_shiftr_eq.
      rewrite !tnumZ_tnum_id_eq.
      rewrite !to_tnumZ_ifelse.
      assert (Hcond: forall x, Int64.eq (Int64.and x Int64.one) Int64.one
              = (Z.land (Int64.unsigned x) 1 =? 1)).
      { intros. unfold Int64.eq. rewrite <- Zland_and. rewrite Int64.unsigned_one.
        destruct (Z.eqb_spec (Z.land (Int64.unsigned x) 1) 1) as [E|E].
        - rewrite E. reflexivity.
        - apply Coqlib.zeq_false. apply E. }
      rewrite !Hcond; clear Hcond.
      destruct (Z.land (Int64.unsigned (fst a)) 1 =? 1).
      { rewrite tnum_add_eq.
        rewrite tnumZ_tnum_id_eq.
        change (to_tnumZ (Int64.zero, snd b)) with (0, Int64.unsigned (snd b)).
        apply Int64_repr_mod.
        specialize (Hmod_eq (tnumZ.tnum_add (to_tnumZ acc_m) (0, Int64.unsigned (snd b)))).
        injection Hmod_eq as Hmod_eq1 Hmod_eq2.
        apply Hmod_eq2. }
      destruct (Z.land (Int64.unsigned (snd a)) 1 =? 1).
      { rewrite tnum_add_eq.
        rewrite tnumZ_tnum_id_eq.
        change (to_tnumZ (Int64.zero, Int64.or (fst b) (snd b)))
        with (0, Int64.unsigned (Int64.or (fst b) (snd b))).
        rewrite Zlor_or.
        apply Int64_repr_mod.
        specialize (Hmod_eq (tnumZ.tnum_add (to_tnumZ acc_m) (0, Int64.unsigned (Int64.or (fst b) (snd b))))).
        injection Hmod_eq as Hmod_eq1 Hmod_eq2.
        apply Hmod_eq2. }
      apply Int64_repr_mod.
      assert (to_tnumZ acc_m = mod_pair (to_tnumZ acc_m) (2^64)).
      { unfold to_tnumZ. unfold mod_pair. simpl.
        f_equal; rewrite Z.mod_small; reflexivity + apply Int64.unsigned_range. }
      rewrite H0 at 1; clear H0.
      specialize (Hmod_eq (to_tnumZ acc_m)).
      injection Hmod_eq as Hmod_eq1 Hmod_eq2.
      apply Hmod_eq2.
Qed.

Lemma tnum_mul_eq : forall a b (width : nat),
    0 <= (Z.of_nat width) <= 64 ->
    tnum_mul a b width =
      of_tnumZ (tnumZ.tnum_mul (to_tnumZ a) (to_tnumZ b) width).
Proof.
  intros. unfold tnum_mul, tnumZ.tnum_mul.
  rewrite tnum_add_eq.
  change (to_tnumZ (Int64.mul (fst a) (fst b), Int64.zero)) with
  (Int64.unsigned (Int64.mul (fst a) (fst b)), 0).
  change (fst (to_tnumZ a) * fst (to_tnumZ b), 0) with
  ((Int64.unsigned (fst a)) * (Int64.unsigned (fst b)), 0).
  unfold of_tnumZ.
  rewrite tnum_mul_rec_eq; try lia.
  change (to_tnumZ (Int64.zero, Int64.zero)) with (0, 0).
  assert (Hmod_eq:
    mod_pair (tnumZ.tnum_add 
      (mod_pair (Int64.unsigned (fst a) * Int64.unsigned (fst b), 0) (2^64))
      (mod_pair (tnumZ.tnum_mul_rec width (to_tnumZ a) (to_tnumZ b) (0, 0)) (2^64))) (2^64) =
    mod_pair (tnumZ.tnum_add
      (Int64.unsigned (fst a) * Int64.unsigned (fst b), 0)
      (tnumZ.tnum_mul_rec width (to_tnumZ a) (to_tnumZ b) (0, 0))) (2^64)).
  { apply tnumZ_add_mod; lia + apply pair_mod_mod. }
  injection Hmod_eq as Hmod_eq1 Hmod_eq2.
  assert ((Int64.unsigned (Int64.mul (fst a) (fst b)), 0) = 
  mod_pair (Int64.unsigned (fst a) * Int64.unsigned (fst b), 0) (2^64)).
  { unfold mod_pair. f_equal. unfold fst at 3.
    apply Z.bits_inj; unfold Z.eqf; intros.
    assert (n < 0 \/ 0 <= n < 64 \/ n >= 64) by lia.
    destruct H0 as [H0 | [H0 | H0]].
    - repeat rewrite Z.testbit_neg_r; auto.
    - rewrite !Z.mod_pow2_bits_low; try lia.
      apply testbit_mul; auto.
    - rewrite <- (Z.mod_small (Int64.unsigned (Int64.mul (fst a) (fst b))) (2^64)).
      2:{ apply Int64.unsigned_range. }
      rewrite !Z.mod_pow2_bits_high; try lia. }
  rewrite H0; clear H0.
  rewrite tnumZ_tnum_id_eq.
  f_equal; apply Int64_repr_mod; apply Hmod_eq1 + apply Hmod_eq2.
Qed.
*)

Lemma of_tnumZ_mod_eq : forall x y,
    mod_pair x Int64.modulus = mod_pair y Int64.modulus ->
    of_tnumZ x = of_tnumZ y.
Proof.
  intros [xv xm] [yv ym] Hmod.
  unfold mod_pair in Hmod; simpl in Hmod.
  injection Hmod as Hv Hm.
  unfold of_tnumZ; simpl. f_equal; apply Int64_repr_mod; assumption.
Qed.

Lemma Int64_eq_zero_eqb : forall x,
    Int64.eq x Int64.zero = Z.eqb (Int64.unsigned x) 0.
Proof.
  intros x. unfold Int64.eq. rewrite Int64.unsigned_zero.
  destruct (Z.eqb_spec (Int64.unsigned x) 0) as [Heq | Hneq].
  - rewrite Heq. reflexivity.
  - destruct (Coqlib.zeq (Int64.unsigned x) 0); congruence.
Qed.

Lemma Int64_lsb_eqb : forall x,
    Int64.eq (Int64.and x Int64.one) Int64.one =
      Z.eqb (Z.land (Int64.unsigned x) 1) 1.
Proof.
  intros x. unfold Int64.eq. rewrite <- Zland_and.
  rewrite Int64.unsigned_one.
  destruct (Z.eqb_spec (Z.land (Int64.unsigned x) 1) 1) as [Heq | Hneq].
  - rewrite Heq. reflexivity.
  - destruct (Coqlib.zeq (Z.land (Int64.unsigned x) 1) 1); congruence.
Qed.

Lemma Int64_unsigned_shiftr1_range : forall x,
    0 <= Z.shiftr (Int64.unsigned x) 1 < Int64.modulus.
Proof.
  intros x. change (0 <= Z.shiftr (Int64.unsigned x) 1 < 2 ^ 64).
  apply tnum_rshift1_range. apply Int64.unsigned_range.
Qed.

Lemma tnum_mul_rec_eq : forall fuel a b acc,
    (fuel <= 64)%nat ->
    tnum_mul_rec fuel a b acc =
      of_tnumZ
        (tnumZ.tnum_mul_rec_new fuel
          (to_tnumZ a) (to_tnumZ b) (to_tnumZ acc)).
Proof.
  intros fuel; induction fuel as [| fuel IH]; intros a b acc Hfuel.
  - simpl. rewrite tnum_tnumZ_id. reflexivity.
  - unfold tnum_mul_rec; fold tnum_mul_rec.
    unfold tnumZ.tnum_mul_rec_new; fold tnumZ.tnum_mul_rec_new.
    change (fst (to_tnumZ a)) with (Int64.unsigned (fst a)).
    change (snd (to_tnumZ a)) with (Int64.unsigned (snd a)).
    rewrite !Int64_eq_zero_eqb.
    replace (negb (Int64.unsigned (fst a) =? 0) ||
             negb (Int64.unsigned (snd a) =? 0))%bool
      with (negb ((Int64.unsigned (fst a) =? 0) &&
                  (Int64.unsigned (snd a) =? 0)))%bool by btauto.
    destruct (negb ((Int64.unsigned (fst a) =? 0) &&
                    (Int64.unsigned (snd a) =? 0))) eqn:Hnonzero.
    2:{ symmetry. apply tnum_tnumZ_id. }
    rewrite !Int64_lsb_eqb.
    destruct (Z.land (Int64.unsigned (fst a)) 1 =? 1) eqn:Hvalue.
    + rewrite tnum_add_eq.
      rewrite IH by lia.
      rewrite tnum_shiftl_eq, tnum_shiftr_eq, !tnumZ_tnum_id_eq.
      apply of_tnumZ_mod_eq.
      apply tnum_mul_rec_new_mod_eq;
        unfold to_tnumZ; simpl; apply Int64_unsigned_shiftr1_range.
    + destruct (Z.land (Int64.unsigned (snd a)) 1 =? 1) eqn:Hmask.
      * rewrite tnum_union_eq, tnum_add_eq.
        rewrite IH by lia.
        rewrite tnum_shiftl_eq, tnum_shiftr_eq, !tnumZ_tnum_id_eq.
        apply of_tnumZ_mod_eq.
        apply tnum_mul_rec_new_congr_mod.
        -- simpl. apply Z.mod_pos_bound. lia.
        -- simpl. apply Z.mod_pos_bound. lia.
        -- unfold to_tnumZ; simpl. apply Int64_unsigned_shiftr1_range.
        -- unfold to_tnumZ; simpl. apply Int64_unsigned_shiftr1_range.
        -- apply pair_mod_mod.
        -- apply pair_mod_mod.
        -- rewrite pair_mod_mod.
           apply tnumZ_union_mod; try lia.
           ++ reflexivity.
           ++ apply pair_mod_mod.
      * rewrite IH by lia.
        rewrite tnum_shiftl_eq, tnum_shiftr_eq, !tnumZ_tnum_id_eq.
        assert (Haccmod : to_tnumZ acc =
          mod_pair (to_tnumZ acc) Int64.modulus).
        { unfold to_tnumZ, mod_pair; simpl. f_equal.
          - rewrite Z.mod_small.
            + reflexivity.
            + apply Int64.unsigned_range.
          - rewrite Z.mod_small.
            + reflexivity.
            + apply Int64.unsigned_range. }
        rewrite Haccmod at 1.
        apply of_tnumZ_mod_eq.
        apply tnum_mul_rec_new_mod_eq;
          unfold to_tnumZ; simpl; apply Int64_unsigned_shiftr1_range.
Qed.

Lemma tnum_mul_eq : forall a b,
    tnum_mul a b =
      of_tnumZ (tnumZ.tnum_mul_new (to_tnumZ a) (to_tnumZ b)).
Proof.
  intros a b. unfold tnum_mul, tnumZ.tnum_mul_new.
  apply tnum_mul_rec_eq. lia.
Qed.

Lemma Int64_unsigned_add_nonneg : forall (x y : int64),
  0 <= Int64.unsigned x + Int64.unsigned y.
Proof.
  intros. apply Z.add_nonneg_nonneg; apply Int64.unsigned_range.
Qed.

Lemma Int64_unsigned_add : forall (x y : int64),
  Int64.unsigned x + Int64.unsigned y <= Int64.max_unsigned ->
  Int64.unsigned (Int64.add x y) = Int64.unsigned x + Int64.unsigned y.
Proof.
  intros. unfold Int64.add.
  rewrite Int64.unsigned_repr. reflexivity.
  pose proof (Int64_unsigned_add_nonneg x y).
  lia.
Qed.

Lemma Int64_eq_unsigned : forall x y,
  Int64.eq x y = Z.eqb (Int64.unsigned x) (Int64.unsigned y).
Proof.
  intros. unfold Int64.eq.
  destruct (Z.eqb_spec (Int64.unsigned x) (Int64.unsigned y)) as [E|E].
  - rewrite E. rewrite Coqlib.zeq_true. reflexivity.
  - rewrite Coqlib.zeq_false; lia.
Qed.

Lemma tnum_udiv_eq : forall (a b : tnum),
    Int64.unsigned (fst a) + Int64.unsigned (snd a) <= Int64.max_unsigned ->
    tnum_udiv a b =
      of_tnumZ (tnumZ.tnum_udiv (to_tnumZ a) (to_tnumZ b)).
Proof.
  intros. unfold tnum_udiv, tnumZ.tnum_udiv. simpl.
  rewrite !Int64_eq_unsigned. rewrite Int64.unsigned_zero.
  destruct ((Int64.unsigned (fst b) =? 0) && (Int64.unsigned (snd b) =? 0)).
  { reflexivity. }
  destruct ((Int64.unsigned (snd a) =? 0) && (Int64.unsigned (snd b) =? 0)).
  { reflexivity. }
  destruct (Int64.unsigned (fst b) =? 0) eqn:Hb_v0.
  { reflexivity. }
  unfold of_tnumZ. f_equal. simpl.
  unfold Int64_ones, Int64_size, Int64.divu.
  rewrite Int64_unsigned_add; try lia.
  rewrite Int64.unsigned_repr. reflexivity.
  pose proof (Int64.unsigned_range (fst b)).
  pose proof (Int64_unsigned_add_nonneg (fst a) (snd a)).
  split.
  - apply Z_div_nonneg_nonneg; lia.
  - apply Z.le_trans with (m := Int64.unsigned (fst a) + Int64.unsigned (snd a)).
    2:{ apply H. }
    rewrite <- Z.div_1_r.
    apply Z.div_le_compat_l; lia.
Qed.

Lemma Z_land_Int64_unsigned: forall x y,
  0 <= x <= Int64.max_unsigned ->
  Z.land x (Int64.unsigned (Int64.repr y)) = Z.land x y.
Proof.
  intros.
  rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with (2^64).
  rewrite <- Z.land_ones; try lia.
  rewrite (Z.land_comm y).
  rewrite Z.land_assoc.
  rewrite Z.land_ones; try lia.
  rewrite Z.mod_small.
  - reflexivity.
  - unfold Int64.max_unsigned in H; simpl in H. lia.
Qed.

Lemma Z_land_range_Int64: forall x y,
  0 <= x <= Int64.max_unsigned ->
  0 <= Z.land x y <= Int64.max_unsigned.
Proof.
  intros. split.
  - apply Z.land_nonneg. left. lia.
  - apply (Z.le_trans _ x);
    try apply Zmore.Z_land_leb; lia.
Qed.

Lemma Z_lsb_range_int64 : forall x,
  0 < x <= Int64.max_unsigned ->
  0 < Z.land x (- x) <= Int64.max_unsigned.
Proof.
  intros. unfold Int64.max_unsigned in H.
  apply (Z_lsb_range x Int64.zwordsize).
  simpl in *. lia.
Qed.

Lemma Z_lor_eqm (a b c d: Z) :
  Int64.eqm a c -> Int64.eqm b d ->
  Int64.eqm (Z.lor a b) (Z.lor c d).
Proof.
  intros.
  unfold Int64.eqm in *.
  apply Zbits.eqmod_mod_eq in H, H0;
  try (change Int64.modulus with (2^64); lia).
  apply Zbits.eqmod_same_bits.
  intros.
  change Int64.modulus with (2^(Z.of_nat Int64.wordsize)) in *.
  rewrite !Z.lor_spec.
  rewrite (Z_testbit_mod (Z.of_nat Int64.wordsize) _ a c); try lia.
  rewrite (Z_testbit_mod (Z.of_nat Int64.wordsize) _ b d); try lia.
  reflexivity.
Qed.

Lemma mod_get_low_bits_eq : forall (a b : tnum),
  0 <= Int64.unsigned (fst b) + Int64.unsigned (snd b) <= Int64.max_unsigned ->
  mod_get_low_bits a b = of_tnumZ (tnumZ.mod_get_low_bits (to_tnumZ a) (to_tnumZ b)).
Proof.
  intros. unfold mod_get_low_bits, tnumZ.mod_get_low_bits.
  unfold Int64_odd. simpl.
  destruct (Z.odd (Int64.unsigned (fst b)) || Z.odd (Int64.unsigned (snd b))).
  { reflexivity. }
  unfold of_tnumZ. simpl.
  assert (forall x,
    Int64.and x 
      (Int64.sub (Int64.and (Int64.add (fst b) (snd b)) 
        (Int64.neg (Int64.add (fst b) (snd b)))) Int64.one) = 
    Int64.repr (Z.land (Int64.unsigned x)
      (Z.land (Int64.unsigned (fst b) + Int64.unsigned (snd b))
        (- (Int64.unsigned (fst b) + Int64.unsigned (snd b))) - 1))).
  { intros.
    unfold Int64.and, Int64.sub, Int64.add.
    f_equal.
    destruct (Int64.unsigned (fst b) + Int64.unsigned (snd b)); try lia.
    { rewrite (Int64.unsigned_repr 0); try lia. simpl.
      rewrite (Int64.unsigned_repr 0); try lia. simpl.
      rewrite Int64.unsigned_one.
      apply Z_land_Int64_unsigned.
      apply Int64.unsigned_range_2. }
    f_equal.
    rewrite (Int64.unsigned_repr (Z.pos p)); try lia.
    rewrite Int64.neg_repr.
    rewrite Z_land_Int64_unsigned; try lia.
    rewrite !Int64.unsigned_repr.
    + reflexivity.
    + split.
      * apply Z.land_nonneg. left. lia.
      * apply (Z.le_trans _ (Z.pos p));
        try apply Zmore.Z_land_leb; lia.
    + split.
      * apply Zlt_0_le_0_pred.
        pose proof (Z_lsb_range_int64 (Z.pos p)).
        rewrite Int64.unsigned_repr; lia.
      * apply Z.le_le_pred.
        apply Int64.unsigned_range_2. }
  rewrite !H0. clear H0.
  f_equal.
  unfold Int64.or.
  rewrite Int64.unsigned_repr.
  2:{ apply Z_land_range_Int64. apply Int64.unsigned_range_2. }
  unfold Int64.and, Int64.sub, Int64.add.
  destruct (Int64.unsigned (fst b) + Int64.unsigned (snd b));
  try reflexivity; try lia.
  rewrite !Int64.unsigned_repr; try lia.
  2:{ apply Z_land_range_Int64. apply Int64.unsigned_range_2. }
  rewrite Int64.neg_repr.
  rewrite Z_land_Int64_unsigned; try lia.
  assert (forall x, 0 < x <= Int64.max_unsigned -> 
    Int64.unsigned (Int64.not (Int64.repr (x - 1))) = 2^64 - x).
  { intros. rewrite Int64.unsigned_not.
    rewrite Int64.unsigned_repr.
    - unfold Int64.max_unsigned. rewrite <- Z.sub_add_distr.
      rewrite Zplus_minus. reflexivity.
    - pose proof (Z_lsb_range_int64 x). lia. }
  rewrite H0. clear H0.
  2:{ apply Z_lsb_range_int64. lia. }
  rewrite Z.lnot_pred.
  apply Int64.eqm_samerepr.
  apply Z_lor_eqm.
  { apply Int64.eqm_refl. }
  unfold Int64.eqm. change Int64.modulus with (2^64).
  apply (Zbits.eqmod_trans _ _ ((- Z.land (Z.pos p) (- Z.pos p)) mod (2^64))).
  - apply Zbits.eqmod_refl2.
    rewrite <- (Z.mod_small _ (2^64)).
    + rewrite <- Z.add_opp_r.
      rewrite Z.add_comm.
      rewrite <- (Z.mul_1_l (2 ^ 64)).
      apply Z_mod_plus_full.
    + pose proof (Z_lsb_range_int64 (Z.pos p)).
      change Int64.max_unsigned with (2 ^ 64 - 1) in *. lia.
  - apply Zbits.eqmod_sym. apply Zbits.eqmod_mod. 
    change Int64.modulus with (2^64). lia.
Qed.

Lemma Z_size_range_Int64 : forall x,
  0 <= x <= Int64.max_unsigned -> 0 <= Z_size_Z x <= Int64.zwordsize.
Proof.
  intros. split.
  - apply Z_size_Z_nonneg.
  - unfold Z_size_Z. change Int64.zwordsize with 64.
    destruct x; try lia.
    rewrite (Z.abs_eq _ (Pos2Z.is_nonneg p)).
    apply (Z.le_trans _ (Z.log2 (Int64.max_unsigned) + 1)).
    + pose proof (Z.log2_le_mono (Z.pos p) (Int64.max_unsigned)). lia.
    + simpl. lia.
Qed.

Lemma Z_ones_size_range_Int64 : forall x,
  0 <= x <= Int64.max_unsigned -> 0 <= Z.ones (Z_size_Z x) <= Int64.max_unsigned.
Proof.
  intros. split.
  - apply (Z.le_trans _ x).
    + apply H.
    + apply Z_size_Z_upper_bound. lia.
  - rewrite Z.ones_equiv. unfold Z_size_Z. destruct x; try lia.
    rewrite (Z.abs_eq _ (Pos2Z.is_nonneg p)).
    apply (Z.le_trans _ (Z.pred (2 ^ (Z.log2 (Int64.max_unsigned) + 1)))).
    + pose proof (Z.log2_le_mono (Z.pos p) (Int64.max_unsigned)).
      apply (Z.pred_le_mono (2 ^ (Z.log2 (Z.pos p) + 1))).
      apply Z.pow_le_mono_r; try lia.
    + unfold Int64.max_unsigned. simpl. lia.
Qed.

Lemma Z_land_ones_Int64_eq : forall (a n : Z),
      0 <= n <= Int64.zwordsize -> 
      Z.land (Int64.unsigned (Int64.repr a)) (Z.ones n) = Z.land a (Z.ones n).
Proof.
  intros. rewrite Int64.unsigned_repr_eq.
  rewrite !Z.land_ones; try lia.
  change Int64.modulus with (2^Int64.zwordsize).
  rewrite <- (Z.add_0_r Int64.zwordsize).
  rewrite <- (Z.add_opp_diag_r n).
  rewrite (Z.add_comm n).
  rewrite Z.add_assoc.
  rewrite Z.pow_add_r; try lia.
  rewrite Zaux.Zmod_mod_mult; try lia.
Qed.

Lemma tnum_umod_eq : forall (a b : tnum),
    Int64.unsigned (fst a) + Int64.unsigned (snd a) <= Int64.max_unsigned ->
    Int64.unsigned (fst b) + Int64.unsigned (snd b) <= Int64.max_unsigned ->
    tnum_umod a b =
      of_tnumZ (tnumZ.tnum_umod (to_tnumZ a) (to_tnumZ b)).
Proof.
  intros. unfold tnum_umod, tnumZ.tnum_umod. simpl.
  rewrite !Int64_eq_unsigned. rewrite Int64.unsigned_zero.
  destruct ((Int64.unsigned (fst b) =? 0) && (Int64.unsigned (snd b) =? 0)).
  { rewrite tnum_tnumZ_id. reflexivity. }
  destruct ((Int64.unsigned (snd a) =? 0) && (Int64.unsigned (snd b) =? 0)).
  { reflexivity. }
  unfold Int64_is_pow2.
  destruct ((Int64.unsigned (snd b) =? 0) && (Z_is_pow2 (Int64.unsigned (fst b)))) eqn:E.
  { unfold Z_is_pow2 in E.
    assert (0 < Int64.unsigned (fst b)) by lia.
    unfold of_tnumZ. simpl. f_equal.
    all: unfold Int64.and, Int64.sub;
    rewrite Int64.unsigned_one;
    rewrite Int64.unsigned_repr;
    try reflexivity;
    pose proof (Int64.unsigned_range_2 (fst b));
    split; lia. }
  destruct (Int64.unsigned (fst b) =? 0) eqn:Hb_v0.
  { reflexivity. }
  unfold of_tnumZ. simpl.
  pose proof (Int64_unsigned_add_nonneg (fst a) (snd a)).
  pose proof (Int64_unsigned_add_nonneg (fst b) (snd b)).
  assert (0 <= Z.min (Int64.unsigned (fst a) + Int64.unsigned (snd a))
    (Int64.unsigned (fst b) + Int64.unsigned (snd b)) <= Int64.max_unsigned) by lia.
  f_equal; unfold Int64.and, Int64_ones, Int64_min;
  rewrite mod_get_low_bits_eq; simpl; try lia.
  all: rewrite !Int64_unsigned_add; try lia;
  rewrite (Int64.unsigned_repr (Z.ones (Z_size_Z (Z.min
    (Int64.unsigned (fst a) + Int64.unsigned (snd a))
    (Int64.unsigned (fst b) + Int64.unsigned (snd b))))));
  (rewrite Z_land_ones_Int64_eq; reflexivity + (apply Z_size_range_Int64; lia))
    + (apply Z_ones_size_range_Int64; lia).
Qed.

Theorem tnum_binary_sound :
  forall a b i j f tnum_f tnum_fz fz
         (TNUM_FZ_SOUND : forall a i b j,
             gamma a i -> gamma b j -> gamma (tnum_fz a b) (fz i j))
         (FFZ : forall n,  0 <= n < Int64.zwordsize ->
                           forall i j ,  (Int64.testbit (f i j) n = Z.testbit (fz (Int64.unsigned i) (Int64.unsigned j)) n))
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b)
         (EQ : tnum_f a b = of_tnumZ (tnum_fz (to_tnumZ a) (to_tnumZ b)))
  ,
    mem_tnum (f i j) (tnum_f a b).
Proof.
  intros.
  apply mem_tnum_gamma in MEMA.
  apply mem_tnum_gamma in MEMB.
  rewrite EQ.
  specialize (TNUM_FZ_SOUND _ _ _ _ MEMA MEMB).
  revert TNUM_FZ_SOUND.
  unfold to_tnumZ.
  generalize (Int64.unsigned (fst a), Int64.unsigned (snd a)) as az.
  generalize (Int64.unsigned (fst b), Int64.unsigned (snd b)) as bz.
  intros bz az.
  generalize (tnum_fz az bz) as r.
  destruct r.
  unfold gamma. simpl in *. intros. subst.
  unfold mem_tnum.
  simpl.
  apply Int64.same_bits_eq.
  intros.
  rewrite Int64.testbit_repr by auto.
  rewrite Int64.bits_and by auto.
  rewrite Z.land_spec.
  rewrite Z.lnot_spec by lia.
  rewrite Int64.bits_not by auto.
  rewrite! Int64.testbit_repr by auto.
  rewrite FFZ. reflexivity.
  auto.
Qed.

(** Bit-level view of [mem_tnum].  It is the common proof interface
    for bitwise operations and shifts. *)
Lemma mem_tnum_bit :
  forall i a bit,
    mem_tnum i a ->
    0 <= bit < Int64.zwordsize ->
    Int64.testbit i bit &&
      negb (Int64.testbit (snd a) bit) =
    Int64.testbit (fst a) bit.
Proof.
  intros i a bit Hmem Hbit.
  apply (f_equal (fun x => Int64.testbit x bit)) in Hmem.
  rewrite Int64.bits_and, Int64.bits_not in Hmem by lia.
  exact Hmem.
Qed.

Theorem tnum_and_mem_sound :
  forall a b i j,
    mem_tnum i a ->
    mem_tnum j b ->
    mem_tnum (Int64.and i j) (tnum_and a b).
Proof.
  intros [av am] [bv bm] i j Ha Hb.
  unfold mem_tnum, tnum_and in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  repeat first
    [ rewrite Int64.bits_and by lia
    | rewrite Int64.bits_or by lia
    | rewrite Int64.bits_not by lia ].
  pose proof (mem_tnum_bit i (av, am) bit Ha Hbit) as Hai.
  pose proof (mem_tnum_bit j (bv, bm) bit Hb Hbit) as Hbj.
  simpl in Hai, Hbj.
  destruct (Int64.testbit i bit), (Int64.testbit j bit),
    (Int64.testbit av bit), (Int64.testbit am bit),
    (Int64.testbit bv bit), (Int64.testbit bm bit);
    simpl in Hai, Hbj |- *; congruence.
Qed.

Theorem tnum_or_mem_sound :
  forall a b i j,
    mem_tnum i a ->
    mem_tnum j b ->
    mem_tnum (Int64.or i j) (tnum_or a b).
Proof.
  intros [av am] [bv bm] i j Ha Hb.
  unfold mem_tnum, tnum_or in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  repeat first
    [ rewrite Int64.bits_and by lia
    | rewrite Int64.bits_or by lia
    | rewrite Int64.bits_not by lia ].
  pose proof (mem_tnum_bit i (av, am) bit Ha Hbit) as Hai.
  pose proof (mem_tnum_bit j (bv, bm) bit Hb Hbit) as Hbj.
  simpl in Hai, Hbj.
  destruct (Int64.testbit i bit), (Int64.testbit j bit),
    (Int64.testbit av bit), (Int64.testbit am bit),
    (Int64.testbit bv bit), (Int64.testbit bm bit);
    simpl in Hai, Hbj |- *; congruence.
Qed.

Theorem tnum_xor_mem_sound :
  forall a b i j,
    mem_tnum i a ->
    mem_tnum j b ->
    mem_tnum (Int64.xor i j) (tnum_xor a b).
Proof.
  intros [av am] [bv bm] i j Ha Hb.
  unfold mem_tnum, tnum_xor in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  repeat first
    [ rewrite Int64.bits_and by lia
    | rewrite Int64.bits_or by lia
    | rewrite Int64.bits_xor by lia
    | rewrite Int64.bits_not by lia ].
  pose proof (mem_tnum_bit i (av, am) bit Ha Hbit) as Hai.
  pose proof (mem_tnum_bit j (bv, bm) bit Hb Hbit) as Hbj.
  simpl in Hai, Hbj.
  destruct (Int64.testbit i bit), (Int64.testbit j bit),
    (Int64.testbit av bit), (Int64.testbit am bit),
    (Int64.testbit bv bit), (Int64.testbit bm bit);
    simpl in Hai, Hbj |- *; congruence.
Qed.

Theorem tnum_lshift_mem_sound :
  forall a i shift,
    mem_tnum i a ->
    mem_tnum (Int64.shl i shift) (tnum_lshift a shift).
Proof.
  intros [av am] i shift Hmem.
  unfold mem_tnum, tnum_lshift in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.bits_shl by lia.
  destruct (Coqlib.zlt bit (Int64.unsigned shift)) eqn:Hlt;
    simpl; try reflexivity.
  pose proof
    (mem_tnum_bit i (av, am) (bit - Int64.unsigned shift)
      Hmem) as Hmem_bit.
  simpl in Hmem_bit. apply Hmem_bit.
  pose proof (Int64.unsigned_range shift).
  lia.
Qed.

Theorem tnum_rshift_mem_sound :
  forall a i shift,
    mem_tnum i a ->
    mem_tnum (Int64.shru i shift) (tnum_rshift a shift).
Proof.
  intros [av am] i shift Hmem.
  unfold mem_tnum, tnum_rshift in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.bits_shru by lia.
  destruct
    (Coqlib.zlt (bit + Int64.unsigned shift) Int64.zwordsize)
    eqn:Hlt; simpl; try reflexivity.
  pose proof
    (mem_tnum_bit i (av, am) (bit + Int64.unsigned shift)
      Hmem) as Hmem_bit.
  simpl in Hmem_bit. apply Hmem_bit.
  pose proof (Int64.unsigned_range shift).
  lia.
Qed.

Theorem tnum_arshift_mem_sound :
  forall a i shift,
    mem_tnum i a ->
    mem_tnum (Int64.shr i shift) (tnum_arshift a shift).
Proof.
  intros [av am] i shift Hmem.
  unfold mem_tnum, tnum_arshift in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.bits_shr by lia.
  pose proof
    (mem_tnum_bit i (av, am)
      (if Coqlib.zlt (bit + Int64.unsigned shift) Int64.zwordsize
       then bit + Int64.unsigned shift
       else Int64.zwordsize - 1)
      Hmem) as Hmem_bit.
  simpl in Hmem_bit. apply Hmem_bit.
  destruct
    (Coqlib.zlt (bit + Int64.unsigned shift) Int64.zwordsize)
    eqn:Hlt.
  - pose proof (Int64.unsigned_range shift).
    lia.
  - change Int64.zwordsize with 64. lia.
Qed.

(** Sign/zero extension are bit reindexing operations, so applying the
    same operation to the value and mask components is sound. *)
Theorem tnum_sign_ext_mem_sound :
  forall n a i,
    0 < n <= Int64.zwordsize ->
    mem_tnum i a ->
    mem_tnum
      (Int64.sign_ext n i)
      (tnum_sign_ext n a).
Proof.
  intros n [av am] i Hn Hmem.
  unfold mem_tnum, tnum_sign_ext in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.bits_sign_ext by lia.
  pose proof
    (mem_tnum_bit i (av, am)
      (if Coqlib.zlt bit n then bit else n - 1)
      Hmem) as Hmem_bit.
  simpl in Hmem_bit. apply Hmem_bit.
  destruct (Coqlib.zlt bit n); lia.
Qed.

Theorem tnum_movsx_mem_sound :
  forall c a i,
    mem_tnum i a ->
    mem_tnum
      (Int64.sign_ext (signExtOp2Z c) i)
      (tnum_movsx c a).
Proof.
  intros c a i Hmem.
  unfold tnum_movsx.
  apply tnum_sign_ext_mem_sound; auto.
  change Int64.zwordsize with 64.
  destruct c; simpl; lia.
Qed.

Theorem tnum_movsx_sound :
  forall c a src,
    gamma_val src a ->
    gamma_val
      (eval_movsx W64 c src)
      (tnum_movsx c a).
Proof.
  intros c a src Hsrc.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_movsx_mem_sound. exact Hsrc.
Qed.

Theorem tnum_zero_ext_mem_sound :
  forall n a i,
    mem_tnum i a ->
    mem_tnum
      (Int64.zero_ext n i)
      (tnum_zero_ext n a).
Proof.
  intros n [av am] i Hmem.
  unfold mem_tnum, tnum_zero_ext in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.bits_zero_ext by lia.
  destruct (Coqlib.zlt bit n); simpl; try reflexivity.
  pose proof (mem_tnum_bit i (av, am) bit Hmem Hbit) as Hmem_bit.
  simpl in Hmem_bit. exact Hmem_bit.
Qed.

Theorem tnum_end_trunc_mem_sound :
  forall s a i,
    mem_tnum i a ->
    mem_tnum
      (eval_end_trunction s i)
      (tnum_end_trunc s a).
Proof.
  intros s a i Hmem.
  destruct s; simpl.
  - apply tnum_zero_ext_mem_sound. exact Hmem.
  - apply tnum_zero_ext_mem_sound. exact Hmem.
  - exact Hmem.
Qed.

(** Output-to-input bit maps for the three byte-swap widths. *)
Definition swab16_index (bit : Z) : option Z :=
  if Coqlib.zlt bit 8 then Some (bit + 8)
  else if Coqlib.zlt bit 16 then Some (bit - 8)
  else None.

Definition swab32_index (bit : Z) : option Z :=
  if Coqlib.zlt bit 8 then Some (bit + 24)
  else if Coqlib.zlt bit 16 then Some (bit + 8)
  else if Coqlib.zlt bit 24 then Some (bit - 8)
  else if Coqlib.zlt bit 32 then Some (bit - 24)
  else None.

Definition swab64_index (bit : Z) : option Z :=
  if Coqlib.zlt bit 8 then Some (bit + 56)
  else if Coqlib.zlt bit 16 then Some (bit + 40)
  else if Coqlib.zlt bit 24 then Some (bit + 24)
  else if Coqlib.zlt bit 32 then Some (bit + 8)
  else if Coqlib.zlt bit 40 then Some (bit - 8)
  else if Coqlib.zlt bit 48 then Some (bit - 24)
  else if Coqlib.zlt bit 56 then Some (bit - 40)
  else Some (bit - 56).

Lemma mem_tnum_reindex_sound :
  forall (f : int64 -> int64) (index : Z -> option Z) a i,
    mem_tnum i a ->
    (forall x bit,
      0 <= bit < Int64.zwordsize ->
      Int64.testbit (f x) bit =
        match index bit with
        | Some source => Int64.testbit x source
        | None => false
        end) ->
    (forall bit source,
      0 <= bit < Int64.zwordsize ->
      index bit = Some source ->
      0 <= source < Int64.zwordsize) ->
    mem_tnum (f i) (f (fst a), f (snd a)).
Proof.
  intros f index [av am] i Hmem Hmap Hrange.
  unfold mem_tnum in *; simpl in *.
  apply Int64.same_bits_eq; intros bit Hbit.
  rewrite Int64.bits_and, Int64.bits_not by lia.
  rewrite !Hmap by exact Hbit.
  destruct (index bit) as [source |] eqn:Hindex; simpl.
  - pose proof
      (mem_tnum_bit i (av, am) source Hmem
        (Hrange bit source Hbit Hindex)) as Hmem_bit.
    simpl in Hmem_bit. exact Hmem_bit.
  - reflexivity.
Qed.

Lemma swab16_index_range :
  forall bit source,
    0 <= bit < Int64.zwordsize ->
    swab16_index bit = Some source ->
    0 <= source < Int64.zwordsize.
Proof.
  intros bit source Hbit Hsource.
  unfold swab16_index in Hsource.
  repeat
    match goal with
    | H : context [Coqlib.zlt ?x ?y] |- _ =>
        destruct (Coqlib.zlt x y); simpl in H
    end;
    try discriminate.
  all: inversion Hsource; subst source;
    change Int64.zwordsize with 64 in *; lia.
Qed.

Lemma swab32_index_range :
  forall bit source,
    0 <= bit < Int64.zwordsize ->
    swab32_index bit = Some source ->
    0 <= source < Int64.zwordsize.
Proof.
  intros bit source Hbit Hsource.
  unfold swab32_index in Hsource.
  repeat
    match goal with
    | H : context [Coqlib.zlt ?x ?y] |- _ =>
        destruct (Coqlib.zlt x y); simpl in H
    end;
    try discriminate.
  all: inversion Hsource; subst source;
    change Int64.zwordsize with 64 in *; lia.
Qed.

Lemma swab64_index_range :
  forall bit source,
    0 <= bit < Int64.zwordsize ->
    swab64_index bit = Some source ->
    0 <= source < Int64.zwordsize.
Proof.
  intros bit source Hbit Hsource.
  unfold swab64_index in Hsource.
  repeat
    match goal with
    | H : context [Coqlib.zlt ?x ?y] |- _ =>
        destruct (Coqlib.zlt x y); simpl in H
    end.
  all: inversion Hsource; subst source;
    change Int64.zwordsize with 64 in *; lia.
Qed.

Lemma swab16_testbit :
  forall x bit,
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (swab16 x) bit =
      match swab16_index bit with
      | Some source => Int64.testbit x source
      | None => false
      end.
Proof.
  intros x bit Hbit.
  unfold swab16, swab16_index.
  rewrite Int64.bits_bitfield_insert by
    (change Int64.zwordsize with 64 in Hbit |- *; lia).
  repeat
    match goal with
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl
    | |- context [Coqlib.zle ?x ?y] =>
        destruct (Coqlib.zle x y); simpl
    end.
  all: repeat
    (rewrite Int64.bits_unsigned_bitfield_extract by
      (change Int64.zwordsize with 64 in Hbit |- *; lia)).
  all: repeat
    match goal with
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl
    end.
  all: change Int64.zwordsize with 64 in Hbit.
  all: try reflexivity; try (f_equal; lia); exfalso; lia.
Qed.

Lemma swab32_testbit :
  forall x bit,
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (swab32 x) bit =
      match swab32_index bit with
      | Some source => Int64.testbit x source
      | None => false
      end.
Proof.
  intros x bit Hbit.
  unfold swab32, swab32_index.
  repeat
    (rewrite Int64.bits_bitfield_insert by
      (change Int64.zwordsize with 64 in Hbit |- *; lia)).
  assert
    (bit < 8 \/ 8 <= bit < 16 \/ 16 <= bit < 24 \/
     24 <= bit < 32 \/ 32 <= bit) as Hregion by lia.
  destruct Hregion as [Hregion | [Hregion | [Hregion |
    [Hregion | Hregion]]]].
  all: repeat
    match goal with
    | |- context [Coqlib.proj_sumbool (Coqlib.zlt ?x ?y)] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    | |- context [Coqlib.proj_sumbool (Coqlib.zle ?x ?y)] =>
        destruct (Coqlib.zle x y); simpl; try lia
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    end.
  all: repeat
    (rewrite Int64.bits_unsigned_bitfield_extract by
      (change Int64.zwordsize with 64 in Hbit |- *; lia)).
  all: repeat
    match goal with
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    end.
  all: try reflexivity; try (f_equal; lia);
    exfalso; change Int64.zwordsize with 64 in Hbit; lia.
Qed.

Lemma swab64_testbit :
  forall x bit,
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (swab64 x) bit =
      match swab64_index bit with
      | Some source => Int64.testbit x source
      | None => false
      end.
Proof.
  intros x bit Hbit.
  unfold swab64, swab64_index.
  repeat
    (rewrite Int64.bits_bitfield_insert by
      (change Int64.zwordsize with 64 in Hbit |- *; lia)).
  change Int64.zwordsize with 64 in Hbit.
  assert
    (bit < 8 \/ 8 <= bit < 16 \/ 16 <= bit < 24 \/
     24 <= bit < 32 \/ 32 <= bit < 40 \/ 40 <= bit < 48 \/
     48 <= bit < 56 \/ 56 <= bit) as Hregion by lia.
  destruct Hregion as [Hregion | [Hregion | [Hregion |
    [Hregion | [Hregion | [Hregion | [Hregion | Hregion]]]]]]].
  all: repeat
    match goal with
    | |- context [Coqlib.proj_sumbool (Coqlib.zlt ?x ?y)] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    | |- context [Coqlib.proj_sumbool (Coqlib.zle ?x ?y)] =>
        destruct (Coqlib.zle x y); simpl; try lia
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    end.
  all: repeat
    (rewrite Int64.bits_unsigned_bitfield_extract by
      (change Int64.zwordsize with 64 in Hbit |- *; lia)).
  all: repeat
    match goal with
    | |- context [Coqlib.zlt ?x ?y] =>
        destruct (Coqlib.zlt x y); simpl; try lia
    end.
  all: try reflexivity; try (f_equal; lia);
    exfalso; lia.
Qed.

Theorem tnum_bswap_mem_sound :
  forall s a i,
    mem_tnum i a ->
    mem_tnum (swapn s i) (tnum_bswap s a).
Proof.
  intros s a i Hmem.
  destruct s; unfold tnum_bswap, swapn; simpl.
  - eapply mem_tnum_reindex_sound
      with (index := swab16_index); eauto.
    + apply swab16_testbit.
    + apply swab16_index_range.
  - eapply mem_tnum_reindex_sound
      with (index := swab32_index); eauto.
    + apply swab32_testbit.
    + apply swab32_index_range.
  - eapply mem_tnum_reindex_sound
      with (index := swab64_index); eauto.
    + apply swab64_testbit.
    + apply swab64_index_range.
Qed.

Theorem tnum_end_sound :
  forall e s a dst,
    gamma_val dst a ->
    gamma_val (eval_end e s dst) (tnum_end e s a).
Proof.
  intros e s a dst Hdst.
  destruct dst; simpl in Hdst; try contradiction.
  unfold eval_end, tnum_end.
  destruct e; simpl.
  - destruct Archi.big_endian.
    + apply tnum_bswap_mem_sound. exact Hdst.
    + apply tnum_end_trunc_mem_sound. exact Hdst.
  - destruct Archi.big_endian.
    + apply tnum_end_trunc_mem_sound. exact Hdst.
    + apply tnum_bswap_mem_sound. exact Hdst.
  - apply tnum_bswap_mem_sound. exact Hdst.
Qed.

(** Public, value-level interfaces for bitwise operations. *)
Theorem tnum_and_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.andl dst src) (tnum_and a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_and_mem_sound; assumption.
Qed.

Theorem tnum_or_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.orl dst src) (tnum_or a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_or_mem_sound; assumption.
Qed.

Theorem tnum_xor_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.xorl dst src) (tnum_xor a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_xor_mem_sound; assumption.
Qed.

(** CompCert represents 64-bit shift counts as 32-bit integers at the
    value level, while [tnum] stores the same count in an [int64]. *)
Lemma Int64_shl'_shl :
  forall x n,
    Int64.shl' x n =
    Int64.shl x (Int64.repr (Int.unsigned n)).
Proof.
  intros x n. unfold Int64.shl', Int64.shl.
  rewrite Int64.unsigned_repr; auto.
  pose proof (Int.unsigned_range n) as Hn.
  change Int.modulus with 4294967296 in Hn.
  change Int64.max_unsigned with 18446744073709551615.
  lia.
Qed.

Lemma Int64_shru'_shru :
  forall x n,
    Int64.shru' x n =
    Int64.shru x (Int64.repr (Int.unsigned n)).
Proof.
  intros x n. unfold Int64.shru', Int64.shru.
  rewrite Int64.unsigned_repr; auto.
  pose proof (Int.unsigned_range n) as Hn.
  change Int.modulus with 4294967296 in Hn.
  change Int64.max_unsigned with 18446744073709551615.
  lia.
Qed.

Lemma Int64_shr'_shr :
  forall x n,
    Int64.shr' x n =
    Int64.shr x (Int64.repr (Int.unsigned n)).
Proof.
  intros x n. unfold Int64.shr', Int64.shr.
  rewrite Int64.unsigned_repr; auto.
  pose proof (Int.unsigned_range n) as Hn.
  change Int.modulus with 4294967296 in Hn.
  change Int64.max_unsigned with 18446744073709551615.
  lia.
Qed.

Theorem tnum_lshift_sound :
  forall a dst count,
    gamma_val dst a ->
    Int.ltu count Int64.iwordsize' = true ->
    gamma_val
      (Val.shll dst (Vint count))
      (tnum_lshift a (Int64.repr (Int.unsigned count))).
Proof.
  intros a dst count Hdst Hcount.
  destruct dst; simpl in Hdst; try contradiction.
  simpl. rewrite Hcount. simpl.
  rewrite Int64_shl'_shl.
  apply tnum_lshift_mem_sound. exact Hdst.
Qed.

Theorem tnum_rshift_sound :
  forall a dst count,
    gamma_val dst a ->
    Int.ltu count Int64.iwordsize' = true ->
    gamma_val
      (Val.shrlu dst (Vint count))
      (tnum_rshift a (Int64.repr (Int.unsigned count))).
Proof.
  intros a dst count Hdst Hcount.
  destruct dst; simpl in Hdst; try contradiction.
  simpl. rewrite Hcount. simpl.
  rewrite Int64_shru'_shru.
  apply tnum_rshift_mem_sound. exact Hdst.
Qed.

Theorem tnum_arshift_sound :
  forall a dst count,
    gamma_val dst a ->
    Int.ltu count Int64.iwordsize' = true ->
    gamma_val
      (Val.shrl dst (Vint count))
      (tnum_arshift a (Int64.repr (Int.unsigned count))).
Proof.
  intros a dst count Hdst Hcount.
  destruct dst; simpl in Hdst; try contradiction.
  simpl. rewrite Hcount. simpl.
  rewrite Int64_shr'_shr.
  apply tnum_arshift_mem_sound. exact Hdst.
Qed.

Theorem tnum_add_mem_sound :
  forall a b i j,
    mem_tnum i a ->
    mem_tnum j b ->
    mem_tnum (Int64.add i j) (tnum_add a b).
Proof.
  intros.
  apply tnum_binary_sound
    with (tnum_fz := tnumZ.tnum_add) (fz := Z.add); auto.
  - intros.
    apply tnumZ_add_sound.tnum_add_sound; auto.
  - intros.
    apply testbit_add; auto.
  - apply tnum_add_eq.
Qed.

Theorem tnum_add_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.addl dst src) (tnum_add a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl.
  apply tnum_add_mem_sound; assumption.
Qed.

Theorem tnum_sub_mem_sound :
  forall a b i j
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    mem_tnum (Int64.sub i j) (tnum_sub a b).
Proof.
  intros.
  apply tnum_binary_sound with (tnum_fz := tnumZ.tnum_sub) (fz:= Z.sub); auto.
  - intros.
    apply tnumZ_sub_sound.tnum_sub_sound; auto.
  - intros.
    apply testbit_sub ; auto.
  - apply tnum_sub_eq.
Qed.

Theorem tnum_sub_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.subl dst src) (tnum_sub a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_sub_mem_sound; assumption.
Qed.

Theorem tnum_binary_sound_ge_0_width :
  forall a b i j f tnum_f tnum_fz fz
         (TNUM_FZ_SOUND : forall a i b j,
            tnum_ge_inv a -> tnum_ge_inv b -> gamma a i -> gamma b j -> gamma (tnum_fz a b (Z_size i)) (fz i j))
         (FFZ : forall n,  0 <= n < Int64.zwordsize ->
                           forall i j ,  (Int64.testbit (f i j) n = Z.testbit (fz (Int64.unsigned i) (Int64.unsigned j)) n))
         (GEA : tnum_ge_inv (to_tnumZ a))
         (GEB : tnum_ge_inv (to_tnumZ b))
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b)
         (EQ : tnum_f a b (Z_size (Int64.unsigned i)) = of_tnumZ (tnum_fz (to_tnumZ a) (to_tnumZ b) (Z_size (Int64.unsigned i))))
  ,
    mem_tnum (f i j) (tnum_f a b (Z_size (Int64.unsigned i))).
Proof.
  intros.
  apply mem_tnum_gamma in MEMA.
  apply mem_tnum_gamma in MEMB.
  rewrite EQ.
  specialize (TNUM_FZ_SOUND _ _ _ _ GEA GEB MEMA MEMB).
  revert TNUM_FZ_SOUND.
  unfold to_tnumZ.
  generalize (Int64.unsigned (fst a), Int64.unsigned (snd a)) as az.
  generalize (Int64.unsigned (fst b), Int64.unsigned (snd b)) as bz.
  intros bz az.
  generalize (tnum_fz az bz) as r.
  destruct r.
  unfold gamma. simpl in *. intros. subst.
  unfold mem_tnum.
  simpl.
  apply Int64.same_bits_eq.
  intros.
  rewrite Int64.testbit_repr by auto.
  rewrite Int64.bits_and by auto.
  rewrite Z.land_spec.
  rewrite Z.lnot_spec by lia.
  rewrite Int64.bits_not by auto.
  rewrite! Int64.testbit_repr by auto.
  rewrite FFZ. reflexivity.
  auto.
Qed.

(* Old multiplication soundness theorem; retained during migration.
Theorem tnum_mul_sound :
  forall a b i j
         (GEA : tnum_ge_inv (to_tnumZ a))
         (GEB : tnum_ge_inv (to_tnumZ b))
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    mem_tnum (Int64.mul i j) (tnum_mul a b (Z_size (Int64.unsigned i))).
Proof.
  intros.
  apply tnum_binary_sound_ge_0_width with (tnum_fz := tnumZ.tnum_mul) (fz:= Z.mul); auto.
  - intros.
    apply tnumZ_mul_sound.tnum_mul_sound; auto.
  - intros.
    apply testbit_mul ; auto.
  - apply tnum_mul_eq.
    rewrite Z_size_equiv.
    apply Z_size_range_Int64.
    apply Int64.unsigned_range_2.
Qed.
*)

Theorem tnum_mul_mem_sound :
  forall a b i j
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    mem_tnum (Int64.mul i j) (tnum_mul a b).
Proof.
  intros a b i j MEMA MEMB.
  pose proof (mem_tnum_gamma i a MEMA) as Hga.
  pose proof (mem_tnum_gamma j b MEMB) as Hgb.
  pose proof (tnumZ_mul_sound.tnum_mul_new_sound
    (to_tnumZ a) (to_tnumZ b)
    (Int64.unsigned i) (Int64.unsigned j)
    Hga Hgb (Int64.unsigned_range i)) as Hsound.
  rewrite tnum_mul_eq.
  destruct (tnumZ.tnum_mul_new (to_tnumZ a) (to_tnumZ b))
    as [rv rm] eqn:Hmul in Hsound |- *.
  unfold gamma in Hsound; simpl in Hsound.
  unfold mem_tnum, of_tnumZ; simpl.
  apply Int64.same_bits_eq.
  intros n Hn.
  rewrite Int64.bits_and by auto.
  rewrite Int64.bits_not by auto.
  rewrite !Int64.testbit_repr by auto.
  rewrite testbit_mul by auto.
  rewrite <- Hsound.
  rewrite Z.land_spec, Z.lnot_spec by lia.
  reflexivity.
Qed.

Theorem tnum_mul_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (Val.mull dst src) (tnum_mul a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst; simpl in Hdst; try contradiction.
  destruct src; simpl in Hsrc; try contradiction.
  simpl. apply tnum_mul_mem_sound; assumption.
Qed.

Theorem tnum_binary_sound_ge_0 :
  forall a b i j f tnum_f tnum_fz fz
         (TNUM_FZ_SOUND : forall a i b j,
             tnum_ge_inv a -> tnum_ge_inv b -> gamma a i -> gamma b j -> gamma (tnum_fz a b) (fz i j))
         (FFZ : forall n,  0 <= n < Int64.zwordsize ->
                           forall i j ,  (Int64.testbit (f i j) n = Z.testbit (fz (Int64.unsigned i) (Int64.unsigned j)) n))
         (GEA : tnum_ge_inv (to_tnumZ a))
         (GEB : tnum_ge_inv (to_tnumZ b))
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b)
         (EQ : tnum_f a b = of_tnumZ (tnum_fz (to_tnumZ a) (to_tnumZ b)))
  ,
    mem_tnum (f i j) (tnum_f a b).
Proof.
  intros.
  apply mem_tnum_gamma in MEMA.
  apply mem_tnum_gamma in MEMB.
  rewrite EQ.
  specialize (TNUM_FZ_SOUND _ _ _ _ GEA GEB MEMA MEMB).
  revert TNUM_FZ_SOUND.
  unfold to_tnumZ.
  generalize (Int64.unsigned (fst a), Int64.unsigned (snd a)) as az.
  generalize (Int64.unsigned (fst b), Int64.unsigned (snd b)) as bz.
  intros bz az.
  generalize (tnum_fz az bz) as r.
  destruct r.
  unfold gamma. simpl in *. intros. subst.
  unfold mem_tnum.
  simpl.
  apply Int64.same_bits_eq.
  intros.
  rewrite Int64.testbit_repr by auto.
  rewrite Int64.bits_and by auto.
  rewrite Z.land_spec.
  rewrite Z.lnot_spec by lia.
  rewrite Int64.bits_not by auto.
  rewrite! Int64.testbit_repr by auto.
  rewrite FFZ. reflexivity.
  auto.
Qed.

Lemma to_tnumZ_ge :
  forall a, tnum_ge_inv (to_tnumZ a).
Proof.
  intros [av am].
  unfold tnum_ge_inv, to_tnumZ; simpl.
  split; pose proof (Int64.unsigned_range av);
    pose proof (Int64.unsigned_range am); lia.
Qed.

Lemma Int64_divu_zero :
  forall i, Int64.divu i Int64.zero = Int64.zero.
Proof.
  intros i. unfold Int64.divu.
  rewrite Int64.unsigned_zero, Zdiv_0_r.
  reflexivity.
Qed.

Lemma Int64_modu_zero :
  forall i, Int64.modu i Int64.zero = i.
Proof.
  intros i. unfold Int64.modu.
  rewrite Int64.unsigned_zero, Zmod_0_r.
  apply Int64.repr_unsigned.
Qed.

(** CompCert leaves division and remainder by zero at the integer
    level total as well.  These equations connect that representation
    to the explicit eBPF cases in [eval_div_u64] and [eval_mod_u64]. *)
Lemma eval_div_u64_vlong :
  forall i j,
    eval_div_u64 (Vlong i) (Vlong j) =
    Vlong (Int64.divu i j).
Proof.
  intros i j.
  unfold eval_div_u64, Val.divlu.
  destruct (Int64.eq j Int64.zero) eqn:Hzero.
  - apply Int64.same_if_eq in Hzero. subst j.
    destruct (Val.eq (Vlong Int64.zero) (Vlong Int64.zero))
      as [Heq | Hneq].
    + rewrite Int64_divu_zero. reflexivity.
    + exfalso. apply Hneq. reflexivity.
  - reflexivity.
Qed.

Lemma eval_mod_u64_vlong :
  forall i j,
    eval_mod_u64 (Vlong i) (Vlong j) =
    Vlong (Int64.modu i j).
Proof.
  intros i j.
  unfold eval_mod_u64, Val.modlu.
  destruct (Int64.eq j Int64.zero) eqn:Hzero.
  - apply Int64.same_if_eq in Hzero. subst j.
    destruct (Val.eq (Vlong Int64.zero) (Vlong Int64.zero))
      as [Heq | Hneq].
    + rewrite Int64_modu_zero. reflexivity.
    + exfalso. apply Hneq. reflexivity.
  - reflexivity.
Qed.

(** Soundness for the total eBPF unsigned division semantics:
    division by zero returns zero. *)
Theorem tnum_udiv_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (eval_div_u64 dst src) (tnum_udiv a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst as [ | | i | | | ]; simpl in Hdst; try contradiction.
  destruct src as [ | | j | | | ]; simpl in Hsrc; try contradiction.
  rewrite eval_div_u64_vlong. simpl.
  eapply tnum_binary_sound_ge_0
    with (tnum_fz := tnumZ.tnum_udiv) (fz := Z.div).
  - intros.
    apply tnumZ_udiv_sound.tnum_udiv_sound; auto.
  - intros.
    apply testbit_divu; auto.
  - apply to_tnumZ_ge.
  - apply to_tnumZ_ge.
  - exact Hdst.
  - exact Hsrc.
  - apply tnum_udiv_eq; auto.
    apply (mem_tnum_range _ _ Hdst).
Qed.

(** Soundness for the total eBPF unsigned remainder semantics:
    remainder by zero leaves the dividend unchanged. *)
Theorem tnum_umod_sound :
  forall a b dst src,
    gamma_val dst a ->
    gamma_val src b ->
    gamma_val (eval_mod_u64 dst src) (tnum_umod a b).
Proof.
  intros a b dst src Hdst Hsrc.
  destruct dst as [ | | i | | | ]; simpl in Hdst; try contradiction.
  destruct src as [ | | j | | | ]; simpl in Hsrc; try contradiction.
  rewrite eval_mod_u64_vlong. simpl.
  eapply tnum_binary_sound_ge_0
    with (tnum_fz := tnumZ.tnum_umod) (fz := Z.modulo).
  - intros.
    apply tnumZ_umod_sound.tnum_umod_sound; auto.
  - intros.
    apply testbit_modu; auto.
  - apply to_tnumZ_ge.
  - apply to_tnumZ_ge.
  - exact Hdst.
  - exact Hsrc.
  - apply tnum_umod_eq; auto.
    apply (mem_tnum_range _ _ Hdst).
    apply (mem_tnum_range _ _ Hsrc).
Qed.

Lemma testbit_sign_pos_smod:
  forall t,
    0 <= Int64.signed t <->
      Int64.testbit t (Int64.zwordsize - 1) = false.
Proof.
  split.
  - intros.
    unfold Int64.signed in H.
    unfold Int64.testbit.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + eapply Zbits.Zbits_unsigned_range with (n:= 63).
      * lia.
      * change Int64.half_modulus with (two_p 63) in Hl.
        lia.
      * change Int64.zwordsize with 64.
        lia.
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      change Int64.half_modulus with 9223372036854775808 in Hl.
      change Int64.modulus with 18446744073709551616 in H.
      change Int64.max_unsigned with 18446744073709551615 in Heq.
      lia.
  - intros.
    unfold Int64.signed.
    unfold Int64.testbit in H.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      lia.
    + rewrite Z.testbit_false in H.
      * change Int64.half_modulus with 9223372036854775808 in Hl.
        change Int64.zwordsize with 64 in H.
        change Int64.modulus with 18446744073709551616.
        lia.
      * change Int64.zwordsize with 64.
        lia.
Qed.

Lemma testbit_sign_neg_smod:
  forall t,
    Int64.signed t < 0 <->
      Int64.testbit t (Int64.zwordsize - 1) = true.
Proof.
  split; intros.
  - unfold Int64.signed in H.
    unfold Int64.testbit.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      lia.
    + change Int64.zwordsize with 64.
      rewrite Z.testbit_true; [| lia].
      simpl.
      change Int64.modulus with 18446744073709551616 in H.
      change Int64.half_modulus with 9223372036854775808 in Hl.
      change (Z.pow_pos 2 63) with 9223372036854775808.
      lia.
  - unfold Int64.signed.
    unfold Int64.testbit in H.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + rewrite Z.testbit_true in H.
      * change Int64.zwordsize with 64 in H.
        change Int64.half_modulus with 9223372036854775808 in Hl.
        lia.
      * change Int64.zwordsize with 64.
        lia.
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      change Int64.max_unsigned with 18446744073709551615 in Heq.
      change Int64.modulus with 18446744073709551616.
      lia.
Qed.

Lemma Clt_Zlt_signed_smod:
  forall ofs hi,
    Int64.lt ofs hi = true <-> Int64.signed ofs < Int64.signed hi.
Proof.
  intros.
  split; intro H.
  - unfold Int64.lt in H.
    destruct (Coqlib.zlt _ _) in H; try inversion H.
    assumption.
  - unfold Int64.lt.
    destruct (Coqlib.zlt _ _); lia.
Qed.

Lemma Clt_Zlt_signed_false_smod:
  forall ofs hi,
    Int64.lt ofs hi = false <-> Int64.signed hi <= Int64.signed ofs.
Proof.
  intros.
  split; intro H.
  - unfold Int64.lt in H.
    destruct (Coqlib.zlt _ _) in H; try inversion H.
    lia.
  - unfold Int64.lt.
    destruct (Coqlib.zlt _ _); lia.
Qed.

Lemma tnum_nonnegative_sound :
  forall a i
         (MEMA : mem_tnum i a),
    tnum_nonnegative a = true ->
    0 <= Int64.signed i.
Proof.
  intros a i MEMA Hnonneg.
  unfold tnum_nonnegative in Hnonneg.
  apply negb_true_iff in Hnonneg.
  unfold Int64_msb in Hnonneg.
  rewrite Clt_Zlt_signed_false_smod in Hnonneg.
  unfold get_signed_max in Hnonneg.
  change (Int64.signed Int64.zero) with 0 in Hnonneg.
  apply testbit_sign_pos_smod.
  apply Bool.not_true_iff_false.
  intro Hi63.
  assert (Hor63 : Int64.testbit (Int64.or (fst a) (snd a))
                    (Int64.zwordsize - 1) = true).
  {
    unfold mem_tnum in MEMA.
    assert (Hbit : Int64.testbit (Int64.and i (Int64.not (snd a)))
                    (Int64.zwordsize - 1) =
                   Int64.testbit (fst a) (Int64.zwordsize - 1)).
    { rewrite MEMA. reflexivity. }
    rewrite Int64.bits_and in Hbit by (change Int64.zwordsize with 64; lia).
    rewrite Int64.bits_not in Hbit by (change Int64.zwordsize with 64; lia).
    rewrite Hi63 in Hbit.
    rewrite Int64.bits_or by (change Int64.zwordsize with 64; lia).
    destruct (Int64.testbit (snd a) (Int64.zwordsize - 1)) eqn:Hm63.
    - apply Bool.orb_true_intro. right. reflexivity.
    - apply Bool.orb_true_intro. left.
      simpl in Hbit. symmetry. exact Hbit.
  }
  apply testbit_sign_neg_smod in Hor63.
  lia.
Qed.

Lemma tnum_negative_sound :
  forall a i
         (MEMA : mem_tnum i a),
    tnum_negative a = true ->
    Int64.signed i < 0.
Proof.
  intros a i MEMA Hneg.
  unfold tnum_negative, Int64_msb in Hneg.
  rewrite Clt_Zlt_signed_smod in Hneg.
  apply testbit_sign_neg_smod.
  assert (Hv63 : Int64.testbit (fst a) (Int64.zwordsize - 1) = true).
  { apply testbit_sign_neg_smod. exact Hneg. }
  unfold mem_tnum in MEMA.
  assert (Hbit : Int64.testbit (Int64.and i (Int64.not (snd a)))
                  (Int64.zwordsize - 1) =
                 Int64.testbit (fst a) (Int64.zwordsize - 1)).
  { rewrite MEMA. reflexivity. }
  rewrite Int64.bits_and in Hbit by (change Int64.zwordsize with 64; lia).
  rewrite Int64.bits_not in Hbit by (change Int64.zwordsize with 64; lia).
  rewrite Hv63 in Hbit.
  destruct (Int64.testbit i (Int64.zwordsize - 1));
    destruct (Int64.testbit (snd a) (Int64.zwordsize - 1));
    simpl in Hbit; try discriminate; auto.
Qed.

Lemma tnum_low_bits_zero_sound :
  forall a i low_bits
         (MEMA : mem_tnum i a),
    tnum_low_bits_zero a low_bits = true ->
    Int64.and i low_bits = Int64.zero.
Proof.
  intros a i low_bits MEMA Hzero.
  unfold tnum_low_bits_zero in Hzero.
  apply Int64.same_if_eq in Hzero.
  unfold get_signed_max in Hzero.
  apply Int64.same_bits_eq.
  intros n Hn.
  rewrite Int64.bits_and by auto.
  rewrite Int64.bits_zero by auto.
  destruct (Int64.testbit low_bits n) eqn:Hlow; simpl.
  2:{ rewrite Bool.andb_false_r. reflexivity. }
  assert (Hzero_bit :
    Int64.testbit (Int64.and (Int64.or (fst a) (snd a)) low_bits) n =
    Int64.testbit Int64.zero n).
  { rewrite Hzero. reflexivity. }
  rewrite Int64.bits_and in Hzero_bit by auto.
  rewrite Int64.bits_or in Hzero_bit by auto.
  rewrite Int64.bits_zero in Hzero_bit by auto.
  rewrite Hlow in Hzero_bit.
  rewrite Bool.andb_true_r in Hzero_bit.
  simpl in Hzero_bit.
  apply Bool.orb_false_iff in Hzero_bit.
  destruct Hzero_bit as [Hv Hm].
  unfold mem_tnum in MEMA.
  assert (Hmem_bit :
    Int64.testbit (Int64.and i (Int64.not (snd a))) n =
    Int64.testbit (fst a) n).
  { rewrite MEMA. reflexivity. }
  rewrite Int64.bits_and in Hmem_bit by auto.
  rewrite Int64.bits_not in Hmem_bit by auto.
  rewrite Hv, Hm in Hmem_bit.
  destruct (Int64.testbit i n); simpl in Hmem_bit.
  - discriminate Hmem_bit.
  - reflexivity.
Qed.

Lemma Z_size_range_Int64_smod : forall x,
  0 <= x <= Int64.max_unsigned -> 0 <= Z_size_Z x <= Int64.zwordsize.
Proof.
  intros. split.
  - apply Z_size_Z_nonneg.
  - unfold Z_size_Z. change Int64.zwordsize with 64.
    destruct x; try lia.
    rewrite (Z.abs_eq _ (Pos2Z.is_nonneg p)).
    apply (Z.le_trans _ (Z.log2 Int64.max_unsigned + 1)).
    + pose proof (Z.log2_le_mono (Z.pos p) Int64.max_unsigned). lia.
    + simpl. lia.
Qed.

Lemma Int64_ones_testbit_low_smod :
  forall n bit,
    0 <= bit < n ->
    n <= Int64.zwordsize ->
    Int64.testbit (Int64_ones n) bit = true.
Proof.
  intros n bit Hbit Hn.
  unfold Int64_ones.
  rewrite Int64.testbit_repr by (change Int64.zwordsize with 64 in *; lia).
  apply Z.ones_spec_low. lia.
Qed.

Lemma Int64_ones_testbit_high_smod :
  forall n bit,
    0 <= n <= bit ->
    bit < Int64.zwordsize ->
    Int64.testbit (Int64_ones n) bit = false.
Proof.
  intros n bit Hn Hbit.
  unfold Int64_ones.
  rewrite Int64.testbit_repr by (change Int64.zwordsize with 64 in *; lia).
  apply Z.ones_spec_high. lia.
Qed.

Lemma tnum_smod_high_bits_sound :
  forall a res r
         (MEMR : mem_tnum r res),
    (forall bit,
        Int64_size (Int64.or (fst a) (snd a)) <= bit < Int64.zwordsize ->
        Int64.testbit r bit = false) ->
    mem_tnum r (tnum_smod_high_bits a res).
Proof.
  intros a res r MEMR Hhigh.
  unfold tnum_smod_high_bits, mem_tnum in *.
  cbn [fst snd].
  apply Int64.same_bits_eq.
  intros bit Hbit.
  repeat rewrite Int64.bits_and by auto.
  rewrite Int64.bits_not by auto.
  repeat rewrite Int64.bits_and by auto.
  set (size := Int64_size (Int64.or (fst a) (snd a))).
  fold size.
  assert (Hmem_bit :
    Int64.testbit (Int64.and r (Int64.not (snd res))) bit =
    Int64.testbit (fst res) bit).
  { rewrite MEMR. reflexivity. }
  rewrite Int64.bits_and in Hmem_bit by auto.
  rewrite Int64.bits_not in Hmem_bit by auto.
  pose proof (Int64.unsigned_range_2 (Int64.or (fst a) (snd a))) as Hrange.
  assert (Hsize_range : 0 <= size <= Int64.zwordsize).
  { subst size. apply Z_size_range_Int64_smod. lia. }
  destruct (Coqlib.zlt bit size) as [Hlt | Hge].
  - assert (Hmask : Int64.testbit (Int64_ones size) bit = true).
    { apply Int64_ones_testbit_low_smod; lia. }
    change (Int64_size (Int64.or (fst a) (snd a))) with size.
    rewrite Hmask.
    repeat rewrite Bool.andb_true_r.
    exact Hmem_bit.
  - assert (Hmask : Int64.testbit (Int64_ones size) bit = false).
    { apply Int64_ones_testbit_high_smod; lia. }
    change (Int64_size (Int64.or (fst a) (snd a))) with size.
    rewrite Hmask.
    repeat rewrite Bool.andb_false_r.
    simpl.
    rewrite Hhigh; auto.
    subst size. lia.
Qed.

Lemma Int64_mods_min_mone_zero :
  Int64.mods (Int64.repr Int64.min_signed) Int64.mone = Int64.zero.
Proof.
  unfold Int64.mods.
  change (Int64.signed (Int64.repr Int64.min_signed)) with Int64.min_signed.
  change (Int64.signed Int64.mone) with (-1).
  change (Int64.repr (Int64.min_signed mod (-1))) with Int64.zero.
  reflexivity.
Qed.

Lemma Z_rem_mod_divide_smod :
  forall a b d,
    b <> 0 ->
    d <> 0 ->
    (d | b) ->
    (Z.rem a b) mod d = a mod d.
Proof.
  intros a b d Hb Hd Hdiv.
  rewrite Z.rem_eq by auto.
  destruct Hdiv as [q Hq].
  subst b.
  replace (a - q * d * (a ÷ (q * d))) with
    (a + (-(q * (a ÷ (q * d)))) * d) by ring.
  rewrite (Z_mod_plus_full a (-(q * (a ÷ (q * d)))) d).
  reflexivity.
Qed.

Lemma testbit_mods_smod : forall bit x y,
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.mods x y) bit =
      Z.testbit (Z.rem (Int64.signed x) (Int64.signed y)) bit.
Proof.
  intros. unfold Int64.mods.
  rewrite Int64.testbit_repr by auto.
  reflexivity.
Qed.

Lemma Int64_signed_nonzero_smod :
  forall x,
    x <> Int64.zero ->
    Int64.signed x <> 0.
Proof.
  intros x Hx Hsigned.
  apply Hx.
  rewrite <- (Int64.repr_signed x).
  rewrite Hsigned.
  reflexivity.
Qed.

Lemma Int64_signed_testbit_smod :
  forall x bit,
    0 <= bit < Int64.zwordsize ->
    Z.testbit (Int64.signed x) bit = Int64.testbit x bit.
Proof.
  intros x bit Hbit.
  change (Int64.testbit x bit) with (Z.testbit (Int64.unsigned x) bit).
  apply Int64.same_bits_eqm.
  - apply Int64.eqm_signed_unsigned.
  - exact Hbit.
Qed.

Lemma Z_land_ones_zero_divide_smod :
  forall x k,
    0 <= k ->
    Z.land x (Z.ones k) = 0 ->
    (2 ^ k | x).
Proof.
  intros x k Hk Hland.
  apply Znumtheory.Zmod_divide.
  - apply Z.pow_nonzero; lia.
  - rewrite <- Z.land_ones by auto.
    exact Hland.
Qed.

Lemma Z_rem_testbit_divide_smod :
  forall a b bit,
    b <> 0 ->
    0 <= bit ->
    (2 ^ (bit + 1) | b) ->
    Z.testbit (Z.rem a b) bit = Z.testbit a bit.
Proof.
  intros a b bit Hb Hbit Hdiv.
  apply Z_testbit_mod with (n := bit + 1).
  - lia.
  - apply Z_rem_mod_divide_smod with (d := 2 ^ (bit + 1)).
    + exact Hb.
    + apply Z.pow_nonzero; lia.
    + exact Hdiv.
Qed.

Lemma Int64_mods_low_bit_divide_smod :
  forall i j bit,
    j <> Int64.zero ->
    0 <= bit < Int64.zwordsize ->
    (2 ^ (bit + 1) | Int64.signed j) ->
    Int64.testbit (Int64.mods i j) bit = Int64.testbit i bit.
Proof.
  intros i j bit Hj Hbit Hdiv.
  rewrite testbit_mods_smod by auto.
  rewrite Z_rem_testbit_divide_smod.
  - apply Int64_signed_testbit_smod. exact Hbit.
  - apply Int64_signed_nonzero_smod. exact Hj.
  - lia.
  - exact Hdiv.
Qed.

Lemma smod_masked_low_bits_sound :
  forall a i j mask
         (MEMA : mem_tnum i a),
    j <> Int64.zero ->
    (forall bit,
        0 <= bit < Int64.zwordsize ->
        Int64.testbit mask bit = true ->
        (2 ^ (bit + 1) | Int64.signed j)) ->
    mem_tnum (Int64.mods i j)
      (Int64.and (fst a) mask,
       Int64.or (Int64.and (snd a) mask) (Int64.not mask)).
Proof.
  intros a i j mask MEMA Hj Hdiv.
  unfold mem_tnum in *.
  cbn [fst snd].
  apply Int64.same_bits_eq.
  intros bit Hbit.
  rewrite Int64.bits_and by auto.
  repeat rewrite Int64.bits_not by auto.
  rewrite Int64.bits_or by auto.
  rewrite Int64.bits_and by auto.
  rewrite Int64.bits_and by auto.
  repeat rewrite Int64.bits_not by auto.
  destruct (Int64.testbit mask bit) eqn:Hmask.
  - repeat rewrite Bool.andb_true_r.
    simpl.
    rewrite Bool.orb_false_r.
    rewrite Int64_mods_low_bit_divide_smod by eauto.
    assert (Hmem_bit :
      Int64.testbit (Int64.and i (Int64.not (snd a))) bit =
      Int64.testbit (fst a) bit).
    { rewrite MEMA. reflexivity. }
    rewrite Int64.bits_and in Hmem_bit by auto.
    rewrite Int64.bits_not in Hmem_bit by auto.
    exact Hmem_bit.
  - simpl.
    rewrite Bool.orb_true_r.
    repeat rewrite Bool.andb_false_r.
    reflexivity.
Qed.

Lemma Z_pow_divide_mono_smod :
  forall k n,
    0 <= k <= n ->
    (2 ^ k | 2 ^ n).
Proof.
  intros k n Hkn.
  exists (2 ^ (n - k)).
  rewrite <- Z.pow_add_r by lia.
  replace (n - k + k) with n by lia.
  reflexivity.
Qed.

Lemma Int64_signed_divide_unsigned_smod :
  forall j k,
    0 <= k <= Int64.zwordsize ->
    (2 ^ k | Int64.unsigned j) ->
    (2 ^ k | Int64.signed j).
Proof.
  intros j k Hk Hdiv.
  assert (Hmoddiv : (2 ^ k | Int64.modulus)).
  { change Int64.modulus with (2 ^ Int64.zwordsize).
    apply Z_pow_divide_mono_smod. exact Hk. }
  pose proof (Zbits.eqmod_divides _ _ _ _
                (Int64.eqm_signed_unsigned j) Hmoddiv) as Heqm.
  destruct Heqm as [q Hq].
  destruct Hdiv as [p Hp].
  exists (q + p).
  rewrite Hq, Hp.
  ring.
Qed.

Lemma Int64_unsigned_divide_signed_smod :
  forall j k,
    0 <= k <= Int64.zwordsize ->
    (2 ^ k | Int64.signed j) ->
    (2 ^ k | Int64.unsigned j).
Proof.
  intros j k Hk Hdiv.
  assert (Hmoddiv : (2 ^ k | Int64.modulus)).
  { change Int64.modulus with (2 ^ Int64.zwordsize).
    apply Z_pow_divide_mono_smod. exact Hk. }
  pose proof (Zbits.eqmod_divides _ _ _ _
                (Zbits.eqmod_sym _ _ _ (Int64.eqm_signed_unsigned j))
                Hmoddiv) as Heqm.
  destruct Heqm as [q Hq].
  destruct Hdiv as [p Hp].
  exists (q + p).
  rewrite Hq, Hp.
  ring.
Qed.

Lemma Int64_lsb_mask_testbit_smod :
  forall x bit,
    0 <= bit < Int64.zwordsize ->
    Int64.testbit
      (Int64.sub (Int64.and x (Int64.neg x)) Int64.one) bit =
    Z.testbit (Z.land (Int64.unsigned x) (- Int64.unsigned x) - 1) bit.
Proof.
  intros x bit Hbit.
  unfold Int64.sub.
  rewrite Int64.testbit_repr by auto.
  rewrite Int64.unsigned_one.
  assert (Hlsb :
    Int64.unsigned (Int64.and x (Int64.neg x)) =
    Z.land (Int64.unsigned x) (- Int64.unsigned x)).
  { rewrite <- Zland_and.
    unfold Int64.neg.
    rewrite Z_land_Int64_unsigned.
    - reflexivity.
    - apply Int64.unsigned_range_2. }
  rewrite Hlsb.
  reflexivity.
Qed.

Lemma Z_pow2_minus_one_testbit_down_smod :
  forall p bit n,
    Z_pow2 p ->
    Z.testbit (p - 1) bit = true ->
    0 <= n <= bit ->
    Z.testbit (p - 1) n = true.
Proof.
  intros p bit n Hpow Hbit Hn.
  destruct Hpow as [_ [k [Hk Hp]]].
  subst p.
  replace (2 ^ k - 1) with (Z.ones k) in * by
    (rewrite Z.ones_equiv; reflexivity).
  destruct (Coqlib.zlt bit k) as [Hlt | Hge].
  - apply Z.ones_spec_low. lia.
  - rewrite Z.ones_spec_high in Hbit by lia.
    discriminate.
Qed.

Lemma Z_land_ones_zero_of_bits_smod :
  forall x k,
    0 <= k ->
    (forall n, 0 <= n < k -> Z.testbit x n = false) ->
    Z.land x (Z.ones k) = 0.
Proof.
  intros x k Hk Hbits.
  apply Z.bits_inj. unfold Z.eqf. intros n.
  rewrite Z.land_spec.
  rewrite Z.bits_0.
  destruct (Coqlib.zlt n 0) as [Hnneg | Hnnonneg].
  - rewrite Z.testbit_neg_r by exact Hnneg. reflexivity.
  - destruct (Coqlib.zlt n k) as [Hnlt | Hnge].
    + rewrite Hbits by lia. reflexivity.
    + rewrite Z.ones_spec_high by lia.
      rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma mem_tnum_unsigned_bound_smod :
  forall i a,
    mem_tnum i a ->
    Int64.unsigned i <= Int64.unsigned (Int64.or (fst a) (snd a)).
Proof.
  intros i a MEMA.
  pose proof (mem_tnum_gamma _ _ MEMA) as Hgamma.
  assert (Hinv : tnum_ge_inv (to_tnumZ a)).
  { unfold tnum_ge_inv, to_tnumZ. cbn.
    split; [pose proof (Int64.unsigned_range_2 (fst a)) |
            pose proof (Int64.unsigned_range_2 (snd a))]; lia. }
  pose proof (tnum_ge_inv_gamma_bound _ _ Hgamma Hinv) as [_ Hub].
  pose proof (gamma_add_lor _ _ Hgamma) as Hlor.
  simpl in Hub.
  simpl in Hlor.
  rewrite Hlor in Hub.
  rewrite Zlor_or in Hub.
  exact Hub.
Qed.

Lemma Z_testbit_bound_ones_false_smod :
  forall x n bit,
    0 <= x ->
    0 <= n ->
    x <= Z.ones n ->
    n <= bit ->
    Z.testbit x bit = false.
Proof.
  intros x n bit Hx Hn Hbound Hbit.
  destruct (Z.eq_dec x 0) as [Hx0 | Hx0].
  - subst. apply Z.bits_0.
  - apply Z.bits_above_log2.
    + exact Hx.
    + apply Z.log2_lt_pow2; try lia.
      rewrite Z.ones_equiv in Hbound.
      pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn).
      assert (2 ^ n <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia).
      lia.
Qed.

Lemma Int64_mods_high_bits_smod :
  forall a i j bit,
    mem_tnum i a ->
    j <> Int64.zero ->
    Int64_size (Int64.or (fst a) (snd a)) <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.mods i j) bit = false.
Proof.
  intros a i j bit MEMA Hj Hbit.
  set (amax := Int64.unsigned (Int64.or (fst a) (snd a))).
  set (size := Int64_size (Int64.or (fst a) (snd a))).
  pose proof (Int64.unsigned_range_2 (Int64.or (fst a) (snd a))) as Hamax_range.
  fold amax in Hamax_range.
  assert (Hsize_range : 0 <= size <= Int64.zwordsize).
  { subst size. apply Z_size_range_Int64_smod. exact Hamax_range. }
  rewrite testbit_mods_smod by lia.
  destruct (Z.eq_dec size Int64.zwordsize) as [Hsize64 | Hsize64].
  { lia. }
  assert (Hsize_lt : size < Int64.zwordsize) by lia.
  assert (Hamax_ones : amax <= Z.ones size).
  { subst size amax. apply Z_size_Z_upper_bound. lia. }
  assert (Hi_ub : Int64.unsigned i <= amax).
  { subst amax. apply mem_tnum_unsigned_bound_smod. exact MEMA. }
  assert (Hi_signed : Int64.signed i = Int64.unsigned i).
  { apply Int64.signed_eq_unsigned.
    unfold Int64.max_signed.
    rewrite Z.ones_equiv in Hamax_ones.
    change Int64.zwordsize with 64 in *.
    change Int64.half_modulus with (2 ^ 63).
    change Int64.max_signed with (2 ^ 63 - 1).
    assert (2 ^ size <= 2 ^ 63).
    { apply Z.pow_le_mono_r; lia. }
    lia. }
  rewrite Hi_signed.
  assert (Hj_signed : Int64.signed j <> 0).
  { apply Int64_signed_nonzero_smod. exact Hj. }
  assert (Hrem_nonneg : 0 <= Z.rem (Int64.unsigned i) (Int64.signed j)).
  { apply Z.rem_nonneg; auto.
    pose proof (Int64.unsigned_range_2 i). lia. }
  assert (Hrem_bound : Z.rem (Int64.unsigned i) (Int64.signed j) <= Int64.unsigned i).
  { rewrite <- (Z.rem_abs_r (Int64.unsigned i) (Int64.signed j)) by auto.
    apply Z.rem_le.
    - pose proof (Int64.unsigned_range_2 i). lia.
    - apply Z.abs_pos. exact Hj_signed. }
  apply Z_testbit_bound_ones_false_smod with (n := size).
  - exact Hrem_nonneg.
  - lia.
  - lia.
  - lia.
Qed.

Lemma mod_get_low_bits_smod_sound :
  forall a b i j
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    j <> Int64.zero ->
    mem_tnum (Int64.mods i j) (mod_get_low_bits a b).
Proof.
  intros a b i j MEMA MEMB Hj.
  unfold mod_get_low_bits, Int64_odd.
  destruct (Z.odd (Int64.unsigned (fst b)) ||
            Z.odd (Int64.unsigned (snd b))) eqn:Hodd.
  - unfold mem_tnum. cbn [fst snd].
    rewrite Int64.not_mone.
    rewrite Int64.and_zero.
    reflexivity.
  - eapply smod_masked_low_bits_sound; eauto.
    intros bit Hbit Hmask.
    apply Int64_signed_divide_unsigned_smod.
    { lia. }
    apply Z_land_ones_zero_divide_smod with (k := bit + 1).
    { lia. }
    apply Z_land_ones_zero_of_bits_smod.
    { lia. }
    intros n Hn.
    pose proof (mem_tnum_range _ _ MEMB) as Hb_range.
    set (bword := Int64.add (fst b) (snd b)) in *.
    assert (Hbword_unsigned :
      Int64.unsigned bword =
      Int64.unsigned (fst b) + Int64.unsigned (snd b)).
    { subst bword. apply Int64_unsigned_add. exact Hb_range. }
    assert (Hbword_pos : 0 < Int64.unsigned bword).
    { destruct (Z.eq_dec (Int64.unsigned bword) 0) as [Hbword0 | Hbword0].
      2:{ pose proof (Int64.unsigned_range_2 bword). lia. }
      exfalso. apply Hj.
      rewrite Hbword_unsigned in Hbword0.
      assert (Hfst0u : Int64.unsigned (fst b) = 0) by
        (pose proof (Int64.unsigned_range_2 (fst b));
         pose proof (Int64.unsigned_range_2 (snd b)); lia).
      assert (Hsnd0u : Int64.unsigned (snd b) = 0) by
        (pose proof (Int64.unsigned_range_2 (fst b));
         pose proof (Int64.unsigned_range_2 (snd b)); lia).
      assert (Hfst0 : fst b = Int64.zero).
      { rewrite <- (Int64.repr_unsigned (fst b)).
        rewrite Hfst0u. reflexivity. }
      assert (Hsnd0 : snd b = Int64.zero).
      { rewrite <- (Int64.repr_unsigned (snd b)).
        rewrite Hsnd0u. reflexivity. }
      unfold mem_tnum in MEMB.
      rewrite Hsnd0 in MEMB.
      rewrite Int64.not_zero in MEMB.
      rewrite Int64.and_mone in MEMB.
      rewrite Hfst0 in MEMB.
      exact MEMB. }
    assert (HmaskZbit :
      Z.testbit
        (Z.land (Int64.unsigned bword) (- Int64.unsigned bword) - 1)
        bit = true).
    { rewrite <- Int64_lsb_mask_testbit_smod by lia.
      exact Hmask. }
    assert (HmaskZn :
      Z.testbit
        (Z.land (Int64.unsigned bword) (- Int64.unsigned bword) - 1)
        n = true).
    { apply Z_pow2_minus_one_testbit_down_smod with (bit := bit).
      - apply Z_lsb_is_pow2. exact Hbword_pos.
      - exact HmaskZbit.
      - lia. }
    pose proof (Z_testbit_lt_lsb _ _ (proj1 Hn) HmaskZn) as Hbword_n.
    rewrite Hbword_unsigned in Hbword_n.
    pose proof (mem_tnum_gamma _ _ MEMB) as Hgb.
    pose proof (gamma_add_lor _ _ Hgb) as Hlor.
    simpl in Hlor.
    rewrite Hlor in Hbword_n.
    rewrite Z.lor_spec in Hbword_n.
    apply Bool.orb_false_iff in Hbword_n.
    destruct Hbword_n as [Hb_v_n Hb_m_n].
    rewrite <- (gamma_testbit_mask_false_Z _ _ _ _ Hgb Hb_m_n (proj1 Hn)).
    exact Hb_v_n.
Qed.

Lemma mem_tnum_and_mask_refine_smod :
  forall r res mask,
    mem_tnum r res ->
    (forall bit,
        0 <= bit < Int64.zwordsize ->
        Int64.testbit mask bit = false ->
        Int64.testbit r bit = false) ->
    mem_tnum r (Int64.and (fst res) mask, Int64.and (snd res) mask).
Proof.
  intros r res mask MEMR Hmasked.
  unfold mem_tnum in *.
  cbn [fst snd].
  apply Int64.same_bits_eq.
  intros bit Hbit.
  repeat rewrite Int64.bits_and by auto.
  repeat rewrite Int64.bits_not by auto.
  repeat rewrite Int64.bits_and by auto.
  assert (Hmem_bit :
    Int64.testbit (Int64.and r (Int64.not (snd res))) bit =
    Int64.testbit (fst res) bit).
  { rewrite MEMR. reflexivity. }
  rewrite Int64.bits_and in Hmem_bit by auto.
  rewrite Int64.bits_not in Hmem_bit by auto.
  destruct (Int64.testbit mask bit) eqn:Hmask.
  - repeat rewrite Bool.andb_true_r.
    exact Hmem_bit.
  - rewrite Hmasked by auto.
    repeat rewrite Bool.andb_false_l.
    repeat rewrite Bool.andb_false_r.
    reflexivity.
Qed.

Lemma mem_tnum_or_not_and_mask_refine_smod :
  forall r res mask,
    mem_tnum r res ->
    (forall bit,
        0 <= bit < Int64.zwordsize ->
        Int64.testbit mask bit = false ->
        Int64.testbit r bit = true) ->
    mem_tnum r (Int64.or (fst res) (Int64.not mask),
                Int64.and (snd res) mask).
Proof.
  intros r res mask MEMR Hmasked.
  unfold mem_tnum in *.
  cbn [fst snd].
  apply Int64.same_bits_eq.
  intros bit Hbit.
  repeat rewrite Int64.bits_and by auto.
  repeat rewrite Int64.bits_or by auto.
  repeat rewrite Int64.bits_not by auto.
  repeat rewrite Int64.bits_and by auto.
  assert (Hmem_bit :
    Int64.testbit (Int64.and r (Int64.not (snd res))) bit =
    Int64.testbit (fst res) bit).
  { rewrite MEMR. reflexivity. }
  rewrite Int64.bits_and in Hmem_bit by auto.
  rewrite Int64.bits_not in Hmem_bit by auto.
  destruct (Int64.testbit mask bit) eqn:Hmask.
  - repeat rewrite Bool.andb_true_r.
    rewrite Bool.orb_false_r.
    exact Hmem_bit.
  - rewrite Hmasked by auto.
    repeat rewrite Bool.andb_false_r.
    repeat rewrite Bool.andb_true_l.
    rewrite Bool.orb_true_r.
    reflexivity.
Qed.

Lemma tnum_smod_common_sound :
  forall a b i j
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    j <> Int64.zero ->
    mem_tnum (Int64.mods i j)
      (tnum_smod_high_bits a (mod_get_low_bits a b)).
Proof.
  intros a b i j MEMA MEMB Hj.
  eapply tnum_smod_high_bits_sound.
  - apply mod_get_low_bits_smod_sound; auto.
  - intros bit Hbit.
    eapply Int64_mods_high_bits_smod; eauto.
Qed.

Lemma tnum_known_eq_smod :
  forall j b,
    mem_tnum j b ->
    snd b = Int64.zero ->
    fst b = j.
Proof.
  intros.
  unfold mem_tnum in *.
  rewrite H0 in H.
  rewrite Int64.not_zero in H.
  rewrite Int64.and_mone in H.
  auto.
Qed.

Lemma Int64_nonzero_testbit_smod :
  forall x,
    x <> Int64.zero ->
    exists bit,
      0 <= bit < Int64.zwordsize /\
      Int64.testbit x bit = true.
Proof.
  intros x Hx.
  assert (Hunsigned_nonzero : Int64.unsigned x <> 0).
  { intro Hzero.
    apply Hx.
    rewrite <- (Int64.repr_unsigned x).
    rewrite Hzero.
    reflexivity. }
  assert (Hpos : 0 < Int64.unsigned x).
  { pose proof (Int64.unsigned_range_2 x). lia. }
  exists (Z.log2 (Int64.unsigned x)).
  split.
  - split.
    + apply Z.log2_nonneg.
    + pose proof (Int64.unsigned_range_2 x) as Hrange.
      apply Z.log2_lt_pow2.
      * exact Hpos.
      * change Int64.zwordsize with 64.
        change Int64.max_unsigned with (2 ^ 64 - 1) in Hrange.
        lia.
  - change (Int64.testbit x (Z.log2 (Int64.unsigned x))) with
      (Z.testbit (Int64.unsigned x) (Z.log2 (Int64.unsigned x))).
    apply Z.bit_log2. exact Hpos.
Qed.

Lemma Int64_pow2_unsigned_exponent_smod :
  forall x,
    Int64_is_pow2 x = true ->
    exists k,
      0 <= k <= Int64.zwordsize - 1 /\
      Int64.unsigned x = 2 ^ k.
Proof.
  intros x Hpow.
  unfold Int64_is_pow2 in Hpow.
  apply Z_pow2_equiv in Hpow.
  destruct Hpow as [_ [k [Hk Hx]]].
  exists k. split; auto.
  pose proof (Int64.unsigned_range_2 x) as Hrange.
  rewrite <- Hx in Hrange.
  change Int64.zwordsize with 64.
  assert (k < 64).
  { destruct (Coqlib.zlt k 64); auto.
    assert (2 ^ 64 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia).
    change Int64.max_unsigned with (2 ^ 64 - 1) in Hrange.
    lia. }
  lia.
Qed.

Lemma Int64_pow2_low_bits_false_ge_smod :
  forall x k bit,
    Int64.unsigned x = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.sub x Int64.one) bit = false ->
    k <= bit.
Proof.
  intros x k bit Hx Hk Hbit Hmask.
  destruct (Coqlib.zlt bit k) as [Hlt | Hge]; try lia.
  exfalso.
  unfold Int64.sub in Hmask.
  rewrite Int64.testbit_repr in Hmask by auto.
  rewrite Hx, Int64.unsigned_one in Hmask.
  replace (2 ^ k - 1) with (Z.ones k) in Hmask by
    (rewrite Z.ones_equiv; reflexivity).
  rewrite Z.ones_spec_low in Hmask by lia.
  discriminate.
Qed.

Lemma Int64_pow2_low_bits_true_lt_smod :
  forall x k bit,
    Int64.unsigned x = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    0 <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.sub x Int64.one) bit = true ->
    bit < k.
Proof.
  intros x k bit Hx Hk Hbit Hmask.
  unfold Int64.sub in Hmask.
  rewrite Int64.testbit_repr in Hmask by auto.
  rewrite Hx, Int64.unsigned_one in Hmask.
  replace (2 ^ k - 1) with (Z.ones k) in Hmask by
    (rewrite Z.ones_equiv; reflexivity).
  destruct (Coqlib.zlt bit k) as [Hlt | Hge]; auto.
  rewrite Z.ones_spec_high in Hmask by lia.
  discriminate.
Qed.

Lemma Int64_pow2_abs_signed_smod :
  forall x k,
    Int64.unsigned x = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    Z.abs (Int64.signed x) = 2 ^ k.
Proof.
  intros x k Hx Hk.
  unfold Int64.signed.
  rewrite Hx.
  destruct (Coqlib.zlt (2 ^ k) Int64.half_modulus) as [Hlt | Hge].
  - apply Z.abs_eq. lia.
  - change Int64.half_modulus with (2 ^ 63) in Hge.
    change Int64.modulus with (2 ^ 64).
    change Int64.zwordsize with 64 in Hk.
    assert (k = 63).
    { destruct (Coqlib.zlt k 63); auto.
      - assert (2 ^ k < 2 ^ 63) by (apply Z.pow_lt_mono_r; lia).
        lia.
      - lia. }
    subst k.
    replace (2 ^ 63 - 2 ^ 64) with (-(2 ^ 63)) by lia.
    rewrite Z.abs_opp.
    apply Z.abs_eq. lia.
Qed.

Lemma Z_testbit_negative_bound_true_smod :
  forall x k bit,
    0 <= bit ->
    x < 0 ->
    Z.abs x < 2 ^ k ->
    k <= bit ->
    Z.testbit x bit = true.
Proof.
  intros x k bit Hbit_nonneg Hx Habs Hbit.
  destruct (Z.eq_dec x (-1)) as [Hx_m1 | Hx_m1].
  - subst x.
    apply Z_testbit_neg_1.
    exact Hbit_nonneg.
  - apply Z.bits_above_log2_neg.
    + exact Hx.
    + apply Z.log2_lt_pow2.
      * assert (1 < - x) by lia.
        unfold Z.pred. lia.
      * unfold Z.pred.
        rewrite (Z.abs_neq x) in Habs by lia.
        assert (2 ^ k <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia).
        lia.
Qed.

Lemma Z_abs_divisor_divide_smod :
  forall d x p,
    Z.abs d = p ->
    (p | x) ->
    (d | x).
Proof.
  intros d x p Habs [q Hq].
  subst x.
  destruct (Coqlib.zlt d 0) as [Hdneg | Hdnonneg].
  - exists (-q).
    rewrite (Z.abs_neq d) in Habs by lia.
    lia.
  - exists q.
    rewrite (Z.abs_eq d) in Habs by lia.
    lia.
Qed.

Lemma Int64_and_pow2_low_bits_zero_divide_signed_smod :
  forall i j k,
    Int64.unsigned j = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    Int64.and i (Int64.sub j Int64.one) = Int64.zero ->
    (Int64.signed j | Int64.signed i).
Proof.
  intros i j k Hj Hk Hand.
  apply Z_abs_divisor_divide_smod with (p := 2 ^ k).
  - apply Int64_pow2_abs_signed_smod; auto.
  - apply Int64_signed_divide_unsigned_smod.
    + change Int64.zwordsize with 64 in *. lia.
    + apply Z_land_ones_zero_divide_smod.
      * lia.
      * apply Z_land_ones_zero_of_bits_smod.
        { lia. }
        intros n Hn.
        assert (Hlow : Int64.testbit (Int64.sub j Int64.one) n = true).
        { unfold Int64.sub.
          rewrite Int64.testbit_repr by (change Int64.zwordsize with 64 in *; lia).
          rewrite Hj, Int64.unsigned_one.
          replace (2 ^ k - 1) with (Z.ones k) by
            (rewrite Z.ones_equiv; reflexivity).
          apply Z.ones_spec_low. lia. }
        assert (Hzero_bit :
          Int64.testbit (Int64.and i (Int64.sub j Int64.one)) n =
          Int64.testbit Int64.zero n).
        { rewrite Hand. reflexivity. }
        rewrite Int64.bits_and in Hzero_bit by (change Int64.zwordsize with 64 in *; lia).
        rewrite Int64.bits_zero in Hzero_bit by (change Int64.zwordsize with 64 in *; lia).
        rewrite Hlow in Hzero_bit.
        rewrite Bool.andb_true_r in Hzero_bit.
        exact Hzero_bit.
Qed.

Lemma Int64_mods_pow2_nonneg_high_false_smod :
  forall i j k bit,
    Int64.unsigned j = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    j <> Int64.zero ->
    0 <= Int64.signed i ->
    k <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.mods i j) bit = false.
Proof.
  intros i j k bit Hj Hk Hj_nonzero Hi_nonneg Hbit.
  rewrite testbit_mods_smod by lia.
  assert (Hj_signed_nonzero : Int64.signed j <> 0).
  { apply Int64_signed_nonzero_smod. exact Hj_nonzero. }
  set (r := Z.rem (Int64.signed i) (Int64.signed j)).
  assert (Hr_nonneg : 0 <= r).
  { subst r. apply Z.rem_nonneg; auto. }
  assert (Hr_abs : Z.abs r < 2 ^ k).
  { subst r.
    rewrite <- (Int64_pow2_abs_signed_smod j k Hj Hk).
    apply Z.rem_bound_abs. exact Hj_signed_nonzero. }
  assert (Hr_bound : r <= Z.ones k).
  { rewrite Z.ones_equiv.
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)).
    rewrite (Z.abs_eq r) in Hr_abs by lia.
    lia. }
  apply Z_testbit_bound_ones_false_smod with (n := k).
  - exact Hr_nonneg.
  - lia.
  - exact Hr_bound.
  - lia.
Qed.

Lemma Int64_mods_divisor_zero_smod :
  forall i j,
    j <> Int64.zero ->
    (Int64.signed j | Int64.signed i) ->
    Int64.mods i j = Int64.zero.
Proof.
  intros i j Hj Hdiv.
  apply Int64.same_bits_eq.
  intros bit Hbit.
  rewrite testbit_mods_smod by auto.
  rewrite Int64.bits_zero by auto.
  assert (Hj_signed_nonzero : Int64.signed j <> 0).
  { apply Int64_signed_nonzero_smod. exact Hj. }
  rewrite (proj2 (Z.rem_divide _ _ Hj_signed_nonzero) Hdiv).
  apply Z.bits_0.
Qed.

Lemma Z_divide_abs_divisor_smod :
  forall d x,
    (d | x) ->
    (Z.abs d | x).
Proof.
  intros d x [q Hq].
  destruct (Coqlib.zlt d 0) as [Hdneg | Hdnonneg].
  - exists (-q).
    rewrite (Z.abs_neq d) by lia.
    lia.
  - exists q.
    rewrite (Z.abs_eq d) by lia.
    exact Hq.
Qed.

Lemma mem_tnum_low_value_nonzero_not_divide_pow2_smod :
  forall a i j k,
    mem_tnum i a ->
    Int64.unsigned j = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    Int64.and (fst a) (Int64.sub j Int64.one) <> Int64.zero ->
    ~ (2 ^ k | Int64.signed i).
Proof.
  intros a i j k MEMA Hj Hk Hnz Hdiv_signed.
  apply Hnz.
  apply Int64.same_bits_eq.
  intros bit Hbit.
  rewrite Int64.bits_and by auto.
  rewrite Int64.bits_zero by auto.
  destruct (Int64.testbit (Int64.sub j Int64.one) bit) eqn:Hmask.
  2:{ rewrite Bool.andb_false_r. reflexivity. }
  assert (Hbit_lt : bit < k).
  { eapply Int64_pow2_low_bits_true_lt_smod; eauto. }
  assert (Hdiv_unsigned : (2 ^ k | Int64.unsigned i)).
  { apply Int64_unsigned_divide_signed_smod.
    - change Int64.zwordsize with 64 in *. lia.
    - exact Hdiv_signed. }
  assert (Hi_low_zero : Z.land (Int64.unsigned i) (Z.ones k) = 0).
  { rewrite Z.land_ones by lia.
    apply Znumtheory.Zdivide_mod. exact Hdiv_unsigned. }
  assert (Hi_bit_false : Int64.testbit i bit = false).
  { assert (Hzero_bit :
      Z.testbit (Z.land (Int64.unsigned i) (Z.ones k)) bit =
      Z.testbit 0 bit).
    { rewrite Hi_low_zero. reflexivity. }
    rewrite Z.land_spec in Hzero_bit.
    rewrite Z.ones_spec_low in Hzero_bit by lia.
    rewrite Z.bits_0 in Hzero_bit.
    rewrite Bool.andb_true_r in Hzero_bit.
    exact Hzero_bit. }
  unfold mem_tnum in MEMA.
  assert (Hmem_bit :
    Int64.testbit (Int64.and i (Int64.not (snd a))) bit =
    Int64.testbit (fst a) bit).
  { rewrite MEMA. reflexivity. }
  rewrite Int64.bits_and in Hmem_bit by auto.
  rewrite Int64.bits_not in Hmem_bit by auto.
  rewrite Hi_bit_false in Hmem_bit.
  simpl in Hmem_bit.
  rewrite <- Hmem_bit.
  reflexivity.
Qed.

Lemma Int64_mods_pow2_negative_high_true_smod :
  forall i j k bit,
    Int64.unsigned j = 2 ^ k ->
    0 <= k <= Int64.zwordsize - 1 ->
    j <> Int64.zero ->
    Int64.signed i < 0 ->
    ~ (Int64.signed j | Int64.signed i) ->
    k <= bit < Int64.zwordsize ->
    Int64.testbit (Int64.mods i j) bit = true.
Proof.
  intros i j k bit Hj Hk Hj_nonzero Hi_neg Hnot_div Hbit.
  rewrite testbit_mods_smod by lia.
  assert (Hj_signed_nonzero : Int64.signed j <> 0).
  { apply Int64_signed_nonzero_smod. exact Hj_nonzero. }
  set (r := Z.rem (Int64.signed i) (Int64.signed j)).
  assert (Hr_nonzero : r <> 0).
  { intro Hr0. apply Hnot_div.
    apply (proj1 (Z.rem_divide _ _ Hj_signed_nonzero)).
    subst r. exact Hr0. }
  assert (Hr_nonpos : r <= 0).
  { subst r. apply Z.rem_nonpos; lia. }
  assert (Hr_neg : r < 0) by lia.
  assert (Hr_abs : Z.abs r < 2 ^ k).
  { subst r.
    rewrite <- (Int64_pow2_abs_signed_smod j k Hj Hk).
    apply Z.rem_bound_abs. exact Hj_signed_nonzero. }
  apply Z_testbit_negative_bound_true_smod with (k := k).
  - lia.
  - exact Hr_neg.
  - exact Hr_abs.
  - lia.
Qed.

Lemma tnum_smod_pow2_sound :
  forall a b i j
         (MEMA : mem_tnum i a)
         (MEMB : mem_tnum j b),
    snd b = Int64.zero ->
    Int64_is_pow2 (fst b) = true ->
    mem_tnum (Int64.mods i j) (tnum_smod_pow2 a b).
Proof.
  intros a b i j MEMA MEMB Hb_mask Hpow2.
  unfold tnum_smod_pow2.
  set (res := mod_get_low_bits a b).
  set (low_bits := Int64.sub (fst b) Int64.one).
  assert (Hb_eq : fst b = j).
  { eapply tnum_known_eq_smod; eauto. }
  assert (Hj_nonzero : j <> Int64.zero).
  { intro Hj0.
    unfold Int64_is_pow2, Z_is_pow2 in Hpow2.
    rewrite Hb_eq in Hpow2.
    rewrite Hj0 in Hpow2.
    rewrite Int64.unsigned_zero in Hpow2.
    simpl in Hpow2.
    discriminate. }
  assert (Hres : mem_tnum (Int64.mods i j) res).
  { subst res. eapply mod_get_low_bits_smod_sound; eauto. }
  destruct (Int64_pow2_unsigned_exponent_smod _ Hpow2)
    as [k [Hk Hfst_unsigned]].
  assert (Hj_unsigned : Int64.unsigned j = 2 ^ k).
  { rewrite <- Hb_eq. exact Hfst_unsigned. }
  destruct (tnum_nonnegative a || tnum_low_bits_zero a low_bits) eqn:Hcase1.
  - eapply mem_tnum_and_mask_refine_smod; eauto.
    intros bit Hbit Hmask.
    assert (Hkbit : k <= bit).
    { eapply Int64_pow2_low_bits_false_ge_smod with (x := fst b).
      - exact Hfst_unsigned.
      - exact Hk.
      - exact Hbit.
      - subst low_bits. exact Hmask. }
    apply Bool.orb_true_iff in Hcase1.
    destruct Hcase1 as [Hnonneg | Hlowzero].
    + eapply Int64_mods_pow2_nonneg_high_false_smod.
      * exact Hj_unsigned.
      * exact Hk.
      * exact Hj_nonzero.
      * apply tnum_nonnegative_sound with (a := a); auto.
      * lia.
    + assert (Hlowzero_i : Int64.and i low_bits = Int64.zero).
      { apply tnum_low_bits_zero_sound with (a := a); auto. }
      assert (Hmods0 : Int64.mods i j = Int64.zero).
      { apply Int64_mods_divisor_zero_smod.
        - exact Hj_nonzero.
        - eapply Int64_and_pow2_low_bits_zero_divide_signed_smod with (k := k).
          + exact Hj_unsigned.
          + exact Hk.
          + subst low_bits.
            rewrite <- Hb_eq.
            exact Hlowzero_i. }
      rewrite Hmods0; apply Int64.bits_zero; exact Hbit.
  - destruct (tnum_negative a &&
              negb (Int64.eq (Int64.and (fst a) low_bits) Int64.zero)) eqn:Hcase2.
    + eapply mem_tnum_or_not_and_mask_refine_smod; eauto.
      intros bit Hbit Hmask.
      assert (Hkbit : k <= bit).
      { eapply Int64_pow2_low_bits_false_ge_smod with (x := fst b).
        - exact Hfst_unsigned.
        - exact Hk.
        - exact Hbit.
        - subst low_bits. exact Hmask. }
      apply Bool.andb_true_iff in Hcase2.
      destruct Hcase2 as [Hneg Hlow_nonzero_bool].
      apply negb_true_iff in Hlow_nonzero_bool.
      assert (Hlow_nonzero :
        Int64.and (fst a) low_bits <> Int64.zero).
      { intro Hzero.
        rewrite Hzero in Hlow_nonzero_bool.
        rewrite Int64.eq_true in Hlow_nonzero_bool.
        discriminate. }
      eapply Int64_mods_pow2_negative_high_true_smod.
      * exact Hj_unsigned.
      * exact Hk.
      * exact Hj_nonzero.
      * apply tnum_negative_sound with (a := a); auto.
      * intro Hdivj.
        apply (mem_tnum_low_value_nonzero_not_divide_pow2_smod
                 a i j k MEMA Hj_unsigned Hk).
        -- subst low_bits. rewrite Hb_eq in Hlow_nonzero. exact Hlow_nonzero.
        -- apply Z_divide_abs_divisor_smod in Hdivj.
           rewrite (Int64_pow2_abs_signed_smod j k Hj_unsigned Hk) in Hdivj.
           exact Hdivj.
      * lia.
    + exact Hres.
Qed.

Lemma mem_tnum_zero_smod :
  forall i,
    mem_tnum i (i, Int64.zero).
Proof.
  unfold mem_tnum; intros.
  simpl.
  rewrite Int64.not_zero.
  rewrite Int64.and_mone.
  auto.
Qed.

Lemma tnum_unknown_gamma_smod :
  forall i, mem_tnum i (Int64.zero, Int64.mone).
Proof.
  intros. unfold mem_tnum. simpl.
  rewrite Int64.not_mone.
  rewrite Int64.and_zero.
  reflexivity.
Qed.

Theorem tnum_smod_sound :
  forall a b i j
    (H_dst: gamma_val i a)
    (H_src: gamma_val j b),
  gamma_val (eval_mod_s64 i j) (tnum_smod a b).
Proof.
  intros.
  destruct i as [ | | i | | | ]; simpl in H_dst; try contradiction.
  destruct j as [ | | j | | | ]; simpl in H_src; try contradiction.
  unfold tnum_smod.
  rewrite (surjective_pairing a), (surjective_pairing b).
  unfold gamma_val.
  assert (H_dst_pair : mem_tnum i (fst a, snd a)) by
    (rewrite <- (surjective_pairing a); exact H_dst).
  assert (H_src_pair : mem_tnum j (fst b, snd b)) by
    (rewrite <- (surjective_pairing b); exact H_src).
  destruct (Int64.eq (snd b) Int64.zero) eqn:Hb_m.
  {
    apply Int64.same_if_eq in Hb_m.
    apply tnum_known_eq_smod in H_src as Hb_eq; auto.
    destruct (Int64.eq (fst b) Int64.zero) eqn:Hb_v.
    - apply Int64.same_if_eq in Hb_v.
      rewrite Hb_eq in *.
      subst j.
      rewrite Hb_v.
      unfold eval_mod_s64; simpl.
      simpl.
      destruct (Val.eq (Vlong Int64.zero) (Vlong Int64.zero)) as [_ | Hneq].
      + exact H_dst.
      + exfalso. apply Hneq; auto.
    - destruct (Int64.eq (snd a) Int64.zero) eqn:Ha_m.
      + apply Int64.same_if_eq in Ha_m.
        apply tnum_known_eq_smod in H_dst as Ha_eq; auto.
        subst i.
        subst j.
        unfold eval_mod_s64; simpl.
        destruct (Int64.eq (fst b) Int64.zero
                  || Int64.eq (fst a) (Int64.repr Int64.min_signed)
                     && Int64.eq (fst b) Int64.mone) eqn:Hmod.
        * rewrite orb_true_iff in Hmod.
          destruct Hmod as [Hb_zero | Hover].
          -- rewrite Hb_v in Hb_zero. discriminate.
          -- rewrite andb_true_iff in Hover.
             destruct Hover as [Ha_min Hb_mone].
             apply Int64.same_if_eq in Ha_min, Hb_mone.
             rewrite Ha_min, Hb_mone.
             rewrite Int64_mods_min_mone_zero.
             apply mem_tnum_zero_smod.
        * apply mem_tnum_zero_smod.
      + destruct (Int64_is_pow2 (fst b)) eqn:Hpow2.
        * unfold eval_mod_s64; simpl.
          destruct (Int64.eq j Int64.zero
                    || Int64.eq i (Int64.repr Int64.min_signed)
                       && Int64.eq j Int64.mone) eqn:Hmod.
          -- rewrite orb_true_iff in Hmod.
             destruct Hmod as [Hj_zero | Hover].
             ++ apply Int64.same_if_eq in Hj_zero.
                rewrite Hb_eq in Hb_v.
                rewrite Hj_zero in Hb_v.
                rewrite Int64.eq_true in Hb_v.
                discriminate.
             ++ rewrite andb_true_iff in Hover.
                destruct Hover as [Hi_min Hj_mone].
                apply Int64.same_if_eq in Hi_min, Hj_mone.
                subst i; subst j.
                rewrite Hj_mone in *.
                simpl.
                destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.zero)) as [Heq | Heq].
                { inversion Heq. }
                simpl.
                destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq_mone | Hneq].
                2:{ exfalso. apply Hneq; auto. }
                simpl.
                unfold LLONG_MIN.
                destruct (Val.eq (Vlong (Int64.repr Int64.min_signed))
                                 (Vlong (Int64.repr Int64.min_signed))) as [Heq_min | Hneq].
                2:{ exfalso. apply Hneq; auto. }
                simpl.
                rewrite <- Int64_mods_min_mone_zero.
                eapply tnum_smod_pow2_sound; eauto.
          -- eapply tnum_smod_pow2_sound; eauto.
        * unfold eval_mod_s64; simpl.
          destruct (Int64.eq j Int64.zero
                    || Int64.eq i (Int64.repr Int64.min_signed)
                       && Int64.eq j Int64.mone) eqn:Hmod.
          -- rewrite orb_true_iff in Hmod.
             destruct Hmod as [Hj_zero | Hover].
             ++ apply Int64.same_if_eq in Hj_zero.
                rewrite Hb_eq in Hb_v.
                rewrite Hj_zero in Hb_v.
                rewrite Int64.eq_true in Hb_v.
                discriminate.
             ++ rewrite andb_true_iff in Hover.
                destruct Hover as [Hi_min Hj_mone].
                apply Int64.same_if_eq in Hi_min, Hj_mone.
                subst i; subst j.
                rewrite Hj_mone in *.
                simpl.
                destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.zero)) as [Heq | Heq].
                { inversion Heq. }
                simpl.
                destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq_mone | Hneq].
                2:{ exfalso. apply Hneq; auto. }
                simpl.
                unfold LLONG_MIN.
                destruct (Val.eq (Vlong (Int64.repr Int64.min_signed))
                                 (Vlong (Int64.repr Int64.min_signed))) as [Heq_min | Hneq].
                2:{ exfalso. apply Hneq; auto. }
                simpl.
                rewrite <- Int64_mods_min_mone_zero.
                eapply tnum_smod_common_sound; eauto.
                discriminate.
          -- eapply tnum_smod_common_sound; eauto.
             intro Hj_eq.
             rewrite Hj_eq in Hmod.
             simpl in Hmod.
             discriminate.
  }
  {
    destruct (Int64.eq (fst b) Int64.zero) eqn:Hb_v.
    - unfold eval_mod_s64; simpl.
      destruct (Int64.eq j Int64.zero
                || Int64.eq i (Int64.repr Int64.min_signed)
                   && Int64.eq j Int64.mone) eqn:Hmod.
      + rewrite orb_true_iff in Hmod.
        destruct Hmod as [Hj_zero | Hover].
        * apply Int64.same_if_eq in Hj_zero.
          subst j.
          destruct (Val.eq (Vlong Int64.zero) (Vlong Int64.zero)) as [_ | Hneq].
          -- simpl. apply tnum_unknown_gamma_smod.
          -- exfalso. apply Hneq; auto.
        * rewrite andb_true_iff in Hover.
          destruct Hover as [Hi_min Hj_mone].
          apply Int64.same_if_eq in Hi_min, Hj_mone.
          subst i; subst j.
          simpl.
          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.zero)) as [Heq | Heq].
          { inversion Heq. }
          simpl.
          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq_mone | Hneq].
          2:{ exfalso. apply Hneq; auto. }
          simpl.
          unfold LLONG_MIN.
          destruct (Val.eq (Vlong (Int64.repr Int64.min_signed))
                           (Vlong (Int64.repr Int64.min_signed))) as [Heq_min | Hneq].
          2:{ exfalso. apply Hneq; auto. }
          simpl. apply tnum_unknown_gamma_smod.
      + apply tnum_unknown_gamma_smod.
    - unfold eval_mod_s64; simpl.
      destruct (Int64.eq j Int64.zero
                || Int64.eq i (Int64.repr Int64.min_signed)
                   && Int64.eq j Int64.mone) eqn:Hmod.
      + rewrite orb_true_iff in Hmod.
        destruct Hmod as [Hj_zero | Hover].
        * apply Int64.same_if_eq in Hj_zero.
          exfalso.
          subst j.
          unfold mem_tnum in H_src_pair; simpl in H_src_pair.
          rewrite Int64.and_zero_l in H_src_pair.
          rewrite <- H_src_pair in Hb_v.
          rewrite Int64.eq_true in Hb_v.
          discriminate.
        * rewrite andb_true_iff in Hover.
          destruct Hover as [Hi_min Hj_mone].
          apply Int64.same_if_eq in Hi_min, Hj_mone.
          subst i; subst j.
          simpl.
          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.zero)) as [Heq | Heq].
          { inversion Heq. }
          simpl.
          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq_mone | Hneq].
          2:{ exfalso. apply Hneq; auto. }
          simpl.
          unfold LLONG_MIN.
          destruct (Val.eq (Vlong (Int64.repr Int64.min_signed))
                           (Vlong (Int64.repr Int64.min_signed))) as [Heq_min | Hneq].
          2:{ exfalso. apply Hneq; auto. }
          simpl.
          rewrite <- Int64_mods_min_mone_zero.
          eapply tnum_smod_common_sound; eauto.
          discriminate.
      + eapply tnum_smod_common_sound; eauto.
        intro Hj_eq.
        rewrite Hj_eq in Hmod.
        simpl in Hmod.
        discriminate.
  }
Qed.

Theorem tnum_neg_mem_sound :
  forall a i
         (MEMA : mem_tnum i a),
    mem_tnum (Int64.neg i) (tnum_neg a).
Proof.
  intros.
  unfold tnum_neg.
  rewrite <- Int64.sub_zero_r.
  apply tnum_sub_mem_sound.
  - unfold mem_tnum. reflexivity.
  - apply MEMA.
Qed.

Theorem tnum_neg_sound :
  forall a dst,
    gamma_val dst a ->
    gamma_val (Val.negl dst) (tnum_neg a).
Proof.
  intros a dst Hdst.
  destruct dst; simpl in Hdst; try contradiction.
  simpl. apply tnum_neg_mem_sound. exact Hdst.
Qed.

Lemma tnum_unknown_gamma :
  forall i, mem_tnum i (Int64.zero, Int64.mone).
Proof.
  intros. unfold mem_tnum. simpl.
  rewrite Int64.not_mone.
  rewrite Int64.and_zero.
  reflexivity. 
Qed.

Lemma testbit_sign_pos:
  forall t,
    0 <= Int64.signed t <->
      Int64.testbit t (Int64.zwordsize - 1) = false.
Proof.
  split.
  - intros.
    unfold Int64.signed in H.
    unfold Int64.testbit.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + eapply Zbits.Zbits_unsigned_range with (n:= 63).
      * lia.
      * change Int64.half_modulus with (two_p 63) in Hl.
        lia.
      * change Int64.zwordsize with 64.
        lia.
    + pose proof (Int64.unsigned_range_2 t) as Heq.

      change Int64.half_modulus with 9223372036854775808 in Hl.
      change Int64.modulus with 18446744073709551616 in H.
      change Int64.max_unsigned with 18446744073709551615 in Heq.
      lia.
  - intros.
    unfold Int64.signed.
    unfold Int64.testbit in H.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      lia.
    + rewrite Z.testbit_false in H.
      * change Int64.half_modulus with 9223372036854775808 in Hl.
        change Int64.zwordsize with 64 in H.
        change Int64.modulus with 18446744073709551616.
        lia.
      * change Int64.zwordsize with 64.
        lia.
Qed.

Lemma testbit_sign_neg:
  forall t,
    Int64.signed t < 0 <->
      Int64.testbit t (Int64.zwordsize - 1) = true.
Proof.
  split; intros.
  - unfold Int64.signed in H.
    unfold Int64.testbit.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      lia.
    + change Int64.zwordsize with 64.
      rewrite Z.testbit_true; [| lia].
      simpl.
      change Int64.modulus with 18446744073709551616 in H.
      change Int64.half_modulus with 9223372036854775808 in Hl.
      change (Z.pow_pos 2 63) with 9223372036854775808.
      lia.
  - unfold Int64.signed.
    unfold Int64.testbit in H.
    destruct (Coqlib.zlt _ _) as [Hl | Hl].
    + rewrite Z.testbit_true in H.
      * change Int64.zwordsize with 64 in H.
        change Int64.half_modulus with 9223372036854775808 in Hl.
        lia.
      * change Int64.zwordsize with 64.
        lia.
    + pose proof (Int64.unsigned_range_2 t) as Heq.
      change Int64.max_unsigned with 18446744073709551615 in Heq.
      change Int64.modulus with 18446744073709551616.
      lia.
Qed.


Lemma Clt_Zlt_signed:
  forall ofs hi,
    Int64.lt ofs hi = true <-> Int64.signed ofs < Int64.signed hi.
Proof.
  intros.
  split; intro H.
  - unfold Int64.lt in H.
    destruct (Coqlib.zlt _ _) in H; try inversion H.
    assumption.
  - unfold Int64.lt.
    destruct (Coqlib.zlt _ _); lia.
Qed.

Lemma Clt_Zlt_signed_false:
  forall ofs hi,
    Int64.lt ofs hi = false <-> Int64.signed hi <= Int64.signed ofs.
Proof.
  intros.
  split; intro H.
  - unfold Int64.lt in H.
    destruct (Coqlib.zlt _ _) in H; try inversion H.
    lia.
  - unfold Int64.lt.
    destruct (Coqlib.zlt _ _); lia.
Qed.

Lemma tnum_msb: forall a,
  mem_tnum (Int64.repr Int64.min_signed) a ->
  Int64_msb (fst a) = true \/ Int64_msb (snd a) = true.
Proof.
  intros.
  unfold Int64_msb.
  unfold mem_tnum in *.
  rewrite <- H.
  clear. (*
  rewrite <- Int64.not_involutive with (x := Int64.repr Int64.min_signed).
  rewrite <- Int64.not_or_and_not. *)
  pose proof (Classical_Prop.classic (Int64.lt (snd a) Int64.zero = true)) as Heq.
  destruct Heq as [Heq | Heq].
  { auto. }

  left.
  apply not_true_is_false in Heq.
  remember (snd a) as t eqn: Ht.
  clear - Heq.

  rewrite Clt_Zlt_signed_false in Heq.
  rewrite Clt_Zlt_signed.
  change (Int64.signed Int64.zero) with 0 in *.
  rewrite testbit_sign_neg in *.
  rewrite testbit_sign_pos in *.

  rewrite Int64.bits_and.
  2:{ change (Int64.zwordsize) with 64. lia. }
  rewrite andb_true_iff.
  split.
  - change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
    auto.
  - rewrite Int64.bits_not.
    2:{ change (Int64.zwordsize) with 64. lia. }
    rewrite Heq.
    auto.
Qed.

Lemma tnum_union_sound:
  forall i a b,
  mem_tnum i a \/ mem_tnum i b -> mem_tnum i (tnum_union a b).
Proof.
  intros i a b Hm.
  unfold tnum_union.
  destruct a as (a_v & a_m) eqn: Ha.
  destruct b as (b_v & b_m) eqn: Hb.
  unfold mem_tnum in *.
  destruct Hm as [Hm | Hm].
  - simpl in *.
    rewrite <- Hm.
    apply Int64.same_bits_eq.
    intros n Hn.
    repeat (rewrite Int64.bits_and; [| lia]).
    repeat (rewrite Int64.bits_not; [| lia]).
    repeat (rewrite Int64.bits_or;  [| lia]).
    repeat (rewrite Int64.bits_xor; [| lia]).
    repeat (rewrite Int64.bits_and; [| lia]).
    repeat (rewrite Int64.bits_not; [| lia]).
    destruct (Int64.testbit i n); simpl; auto.
    destruct (Int64.testbit a_m n); simpl; auto.
    + rewrite orb_true_r.
      auto.
    + destruct (Int64.testbit b_v n); simpl; auto.
  - simpl in *.
    rewrite <- Hm.
    apply Int64.same_bits_eq.
    intros n Hn.
    repeat (rewrite Int64.bits_and; [| lia]).
    repeat (rewrite Int64.bits_not; [| lia]).
    repeat (rewrite Int64.bits_or;  [| lia]).
    repeat (rewrite Int64.bits_xor; [| lia]).
    repeat (rewrite Int64.bits_and; [| lia]).
    repeat (rewrite Int64.bits_not; [| lia]).
    destruct (Int64.testbit i n); simpl; auto; try lia.
    destruct (Int64.testbit a_m n); simpl; auto; try lia.
    destruct (Int64.testbit a_v n); simpl; auto; try lia.
    + destruct (Int64.testbit b_m n); simpl; auto; try lia.
    + destruct (Int64.testbit b_m n); simpl; auto; try lia.
Qed.

Lemma Int64_mone_msb : Int64_msb Int64.mone = true.
Proof. reflexivity. Qed.

Lemma Int64_zero_msb : Int64_msb Int64.zero = false.
Proof. reflexivity. Qed.

Lemma tnum_abs_ge :
  forall a, tnum_ge_inv (to_tnumZ (tnum_abs a)).
Proof.
  intros.
  unfold tnum_ge_inv, to_tnumZ, tnum_abs.
  split; simpl.
  - remember (@fst u64 u64 match Int64_msb (@fst u64 u64 a) return tnum with
            | true => tnum_neg a
            | false => a
            end) as t eqn: Ht.
    pose proof (Int64.unsigned_range_2 t) as Heq.
    lia.
  - remember (@snd u64 u64 match Int64_msb (@fst u64 u64 a) return tnum with
        | true => tnum_neg a
        | false => a
        end) as t eqn: Ht.
    pose proof (Int64.unsigned_range_2 t) as Heq.
    lia.
Qed.

Lemma mem_tnum_zero:
  forall i,
    mem_tnum i (i, Int64.zero).
Proof.
  unfold mem_tnum; intros.
  simpl.
  rewrite Int64.not_zero.
  rewrite Int64.and_mone.
  auto.
Qed.

Lemma Int64_msb_lt:
  forall b j,
  Int64_msb (fst b) = true -> mem_tnum j b -> Int64.lt j Int64.zero = true.
Proof.
  unfold Int64_msb, mem_tnum; intros.
  destruct b as (b_v & b_m).
  simpl in *.
  rewrite <- H0 in H.
  
  rewrite Clt_Zlt_signed in *.
  change (Int64.signed Int64.zero) with 0 in *.
  rewrite testbit_sign_neg in *.

  rewrite Int64.bits_and in H.
  2:{ change (Int64.zwordsize) with 64. lia. }
  rewrite Int64.bits_not in *.
  2:{ change (Int64.zwordsize) with 64. lia. }
  rewrite andb_true_iff in H.
  destruct H; auto.
Qed.

Lemma Int64_divs_eq:
  forall i j
  (Hi_neg : Int64.lt i Int64.zero = true)
  (Hj_neg : Int64.lt j Int64.zero = true),
  Int64.divs i j = Int64.divu (Int64.neg i) (Int64.neg j).
Proof.
  intros.
  rewrite Clt_Zlt_signed in *.
  change (Int64.signed Int64.zero) with 0 in *.
  apply Int64.same_bits_eq.
  intros n Hi.
  rewrite testbit_divu; [| auto].
  unfold Int64.divs.
  unfold Int64.testbit.
  rewrite <- Int64.repr_signed with (i := i) at 2.
  rewrite <- Int64.repr_signed with (i := j) at 2.
  rewrite ! Int64.neg_repr.
  rewrite <- Zquot.Zquot_opp_opp.
  rewrite Int64.unsigned_repr.
  2:{
    split.
    - apply Zquot.Z_quot_pos; lia.
    - pose proof (Int64.signed_range i) as Hl1.
      pose proof (Int64.signed_range j) as Hl2.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Int64.unsigned_repr with (z := (- Int64.signed i)).
  2:{
    split.
    - lia.
    - pose proof (Int64.signed_range i) as Hl1.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Int64.unsigned_repr with (z := (- Int64.signed j)).
  2:{
    split.
    - lia.
    - pose proof (Int64.signed_range j) as Hl1.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Zquot.Zquot_Zdiv_pos; try lia.
  rewrite Z.div_opp_opp; try lia.
  auto.
Qed.

Lemma Int64_eq_false: forall x y : int64, Int64.eq x y = false -> x <> y.
Proof.
  intros.
  intro HF.
  subst x.
  rewrite Int64.eq_true in H.
  lia.
Qed.

(*
Lemma Int64_divs_eq1:
  forall i j
  (Hi_neg : Int64.lt i Int64.zero = true)
  (Hj_neg : Int64.lt j Int64.zero = false)
  (Hj_neg1 : Int64.eq j Int64.zero = false),
  Int64.divs i j = Int64.neg (Int64.divu (Int64.neg i) j).
Proof.
  intros.
  rewrite Clt_Zlt_signed in *.
  rewrite Clt_Zlt_signed_false in *.
  change (Int64.signed Int64.zero) with 0 in *.
  apply Int64_eq_false in Hj_neg1.
  assert (Ht: Int64.signed j <> 0).
  {
    intro HF. apply Hj_neg1.
    unfold Int64.signed in HF.
    destruct (Coqlib.zlt (Int64.unsigned j)) eqn: Heq.
    - apply Int64.same_bits_eq.
      intros n Hn.
      unfold Int64.testbit, Int64.zero.
      rewrite HF.
      auto.
    - rewrite Z.sub_move_0_r in HF.
      apply Int64.same_bits_eq.
      intros n Hn.
      unfold Int64.testbit, Int64.zero.
      rewrite HF.
      change Int64.modulus with (2^64).
      change (Int64.unsigned (Int64.repr 0)) with 0.
      rewrite Z.bits_0.
      rewrite Z.pow2_bits_false.
      auto.
      change (Int64.zwordsize) with 64 in Hn; lia.
  }
  
  apply Int64.same_bits_eq.
  intros n Hi.
  rewrite Int64.bits_neg.
  rewrite testbit_divu; [| auto].
  unfold Int64.divs.
  unfold Int64.testbit.
  rewrite <- Int64.repr_signed with (i := i) at 2.
  rewrite <- Int64.repr_signed with (i := j) at 2.
  rewrite ! Int64.neg_repr. ../..
  rewrite <- Zquot.Zquot_opp_opp.
  rewrite Int64.unsigned_repr.
  2:{
    split.
    - rewrite Zquot.Zquot_opp_opp.
      Search (_ ÷ _).
      apply Zquot.Z_quot_pos; try lia.
    - pose proof (Int64.signed_range i) as Hl1.
      pose proof (Int64.signed_range j) as Hl2.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Int64.unsigned_repr with (z := (- Int64.signed i)).
  2:{
    split.
    - lia.
    - pose proof (Int64.signed_range i) as Hl1.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Int64.unsigned_repr with (z := (- Int64.signed j)).
  2:{
    split.
    - lia.
    - pose proof (Int64.signed_range j) as Hl1.
      change Int64.max_unsigned with 18446744073709551615 in *.
      change Int64.min_signed with (- 9223372036854775808) in *.
      lia.
  } 
  rewrite Zquot.Zquot_Zdiv_pos; try lia.
  rewrite Z.div_opp_opp; try lia.
  auto.
Qed.

Lemma tnum_udiv_1 :
  forall a, tnum_udiv a (Int64.one, Int64.zero) = a.
Proof.
  (* intros. destruct a as [a_v a_m]. unfold tnum_udiv. simpl.
  change (Int64.eq Int64.one Int64.zero) with false. simpl.
  change (Int64.eq Int64.zero Int64.zero) with true.
  destruct (Int64.eq a_m Int64.zero) eqn:Ha_m0.
  - apply Int64.same_if_eq in Ha_m0. simpl.
    rewrite Int64.divu_one. rewrite <- Ha_m0.
    reflexivity.
  - simpl.   *)
Admitted.
*)

Lemma mem_tnum_min_signed_iff:
  forall a,
  mem_tnum (Int64.repr Int64.min_signed) a <-> 
  mem_tnum (Int64.repr (2 ^ 63)) a.
Proof.
  unfold mem_tnum.
  split; intros H.
  - rewrite <- H.
    apply Int64.same_bits_eq.
    intros i Hi.
    rewrite Int64.bits_and; [| auto].
    rewrite Int64.bits_and; [| auto].
    destruct (Int64.testbit (Int64.not (snd a)) i).
    2:{ rewrite ! andb_false_r. auto. }
    rewrite ! andb_true_r.
    rewrite Int64.testbit_repr; [| auto].
    rewrite Int64.testbit_repr; [| auto].
    rewrite Z.pow2_bits_eqb; [| lia].
    change Int64.min_signed with (- two_p 63).
    rewrite Zbits.Ztestbit_neg_two_p; try lia.
    change Int64.zwordsize with 64 in Hi.
    destruct (Coqlib.zlt _ _); try lia.
  - rewrite <- H.
    apply Int64.same_bits_eq.
    intros i Hi.
    rewrite Int64.bits_and; [| auto].
    rewrite Int64.bits_and; [| auto].
    destruct (Int64.testbit (Int64.not (snd a)) i).
    2:{ rewrite ! andb_false_r. auto. }
    rewrite ! andb_true_r.
    rewrite Int64.testbit_repr; [| auto].
    rewrite Int64.testbit_repr; [| auto].
    rewrite Z.pow2_bits_eqb; [| lia].
    change Int64.min_signed with (- two_p 63).
    rewrite Zbits.Ztestbit_neg_two_p; try lia.
    change Int64.zwordsize with 64 in Hi.
    destruct (Coqlib.zlt _ _); try lia.
Qed.

Lemma Int64_unsigned_ge_0:
  forall i,
  0 <= Int64.unsigned i.
Proof.
  intros.
  pose proof (Int64.unsigned_range_2 i).
  lia.
Qed.

Lemma tnum_known_eq:
  forall j b,
    mem_tnum j b ->
    (snd b) = Int64.zero ->
      fst b = j.
Proof.
  intros.
  unfold mem_tnum in *.
  rewrite H0 in H.
  rewrite Int64.not_zero in H.
  rewrite Int64.and_mone in H.
  auto.
Qed.

Definition mem_tnum_opt (i: int64) (oa: option tnum) : Prop :=
  match oa with
  | Some a => mem_tnum i a
  | None => False
  end.

Theorem tnum_union_opt_sound :
  forall i a b,
  mem_tnum_opt i a \/ mem_tnum_opt i b -> mem_tnum_opt i (tnum_union_opt a b).
Proof.
  intros i oa ob H.
  unfold tnum_union_opt.
  destruct oa as [a|]; destruct ob as [b|]; simpl in *.
  - apply tnum_union_sound. exact H.
  - destruct H; auto; contradiction.
  - destruct H; auto; contradiction.
  - destruct H; contradiction.
Qed.

Lemma tnum_get_positive_sound :
  forall i a a_pos,
    mem_tnum i a ->
    Int64.signed i >= 0 ->
    tnum_get_positive a = Some a_pos ->
    mem_tnum i a_pos.
Proof.
  intros i a a_pos Hmem Hsign Hpos.
  unfold tnum_get_positive in Hpos.
  destruct a as [v m].
  destruct (Int64_msb v) eqn:Hmsbv.
  - discriminate Hpos.
  - destruct (Int64_msb m) eqn:Hmsbm.
    + injection Hpos as <-.
      unfold mem_tnum in *. simpl in *.
      rewrite <- Hmem.
      apply Int64.same_bits_eq. intros n Hn.
      repeat (rewrite Int64.bits_and; [| lia]).
      destruct (Int64.testbit i n) eqn:Hbit_i.
      * repeat (rewrite Int64.bits_not; [| lia]).
        f_equal.
        rewrite Int64.bits_and; [| lia].
        rewrite Int64.bits_not; [| lia].
        unfold Int64_min_signed.
        rewrite Int64.testbit_repr; [| auto].
        assert (Hlt: n < 63 \/ n = 63).
        { change Int64.zwordsize with 64 in Hn; lia. }
        destruct Hlt as [Hlt | Heq].
        --change Int64.min_signed with (- two_p 63).
          rewrite Zbits.Ztestbit_neg_two_p; try lia.
          destruct (Coqlib.zlt n 63).
          ++ simpl. rewrite andb_true_r. reflexivity.
          ++ lia.
        --subst n.
          assert (Hsign_le : 0 <= Int64.signed i) by lia.
          apply testbit_sign_pos in Hsign_le.
          change (Int64.zwordsize - 1) with 63 in Hsign_le.
          rewrite Hsign_le in Hbit_i. discriminate.
      * reflexivity.
    + injection Hpos as <-.
      exact Hmem.
Qed.

Lemma tnum_get_negative_sound :
  forall i a a_neg,
    mem_tnum i a ->
    Int64.signed i < 0 ->
    tnum_get_negative a = Some a_neg ->
    mem_tnum i a_neg.
Proof.
  intros i a a_neg Hmem Hsign Hneg.
  unfold tnum_get_negative in Hneg.
  destruct a as [v m].
  destruct (Int64_msb v) eqn:Hmsbv.
  - injection Hneg as <-.
    exact Hmem.
  - destruct (Int64_msb m) eqn:Hmsbm.
    + injection Hneg as <-.
      unfold mem_tnum in *. simpl in *.
      rewrite <- Hmem.
      apply Int64.same_bits_eq. intros n Hn.
      repeat (
        (rewrite Int64.bits_and; [| lia]) ||
        (rewrite Int64.bits_or;  [| lia]) ||
        (rewrite Int64.bits_not; [| lia])
      ).
      unfold Int64_min_signed.
      rewrite Int64.testbit_repr; [| auto].
      destruct (Int64.testbit i n) eqn:Hbit_i.
      *
        assert (Hlt: n < 63 \/ n = 63).
        { change Int64.zwordsize with 64 in Hn; lia. }
        destruct Hlt as [Hlt | Heq].
        --
          change Int64.min_signed with (- two_p 63).
          rewrite Zbits.Ztestbit_neg_two_p; try lia.
          destruct (Coqlib.zlt n 63); try lia.
          simpl. rewrite andb_true_r. rewrite orb_false_r. reflexivity.
        --
          subst n.
          change Int64.min_signed with (- two_p 63).
          rewrite Zbits.Ztestbit_neg_two_p; try lia.
          destruct (Coqlib.zlt 63 63); try lia.
      *
        assert (Hlt: n < 63 \/ n = 63).
        { change Int64.zwordsize with 64 in Hn; lia. }
        destruct Hlt as [Hlt | Heq].
        --
          change Int64.min_signed with (- two_p 63).
          rewrite Zbits.Ztestbit_neg_two_p; try lia.
          destruct (Coqlib.zlt n 63); try lia.
        --
          subst n.
          assert (Hsign_neg : Int64.signed i < 0) by lia.
          apply testbit_sign_neg in Hsign_neg.
          change (Int64.zwordsize - 1) with 63 in Hsign_neg.
          rewrite Hsign_neg in Hbit_i. discriminate.
    + discriminate Hneg.
Qed.

Lemma calc_pos_pos_sound: forall a b i j a_pos b_pos res,
  mem_tnum i a -> mem_tnum j b ->
  Int64.signed i >= 0 -> Int64.signed j >= 0 ->
  tnum_get_positive a = Some a_pos ->
  tnum_get_positive b = Some b_pos ->
  calc_pos_pos_opt (Some a_pos) (Some b_pos) = Some res -> 
  mem_tnum (Int64.divs i j) res.
Proof.
  intros a b i j a_pos b_pos res Hmem_a Hmem_b Hsign_i Hsign_j Hpos_a Hpos_b Hcalc.
  unfold calc_pos_pos_opt in Hcalc.
  injection Hcalc as <-.
  assert (H_div: Int64.divs i j = Int64.divu i j).
  {
    unfold Int64.divs, Int64.divu.
    assert (Hui: Int64.unsigned i = Int64.signed i).
    { 
      unfold Int64.signed in *. 
      pose proof (Int64.unsigned_range i).
      destruct (Coqlib.zlt (Int64.unsigned i) Int64.half_modulus); lia. 
    }
    assert (Huj: Int64.unsigned j = Int64.signed j).
    { 
      unfold Int64.signed in *. 
      pose proof (Int64.unsigned_range j).
      destruct (Coqlib.zlt (Int64.unsigned j) Int64.half_modulus); lia. 
    }
    rewrite Hui, Huj.
    destruct (Int64.signed j) eqn:Hj_val.
    - reflexivity. 
    - f_equal. apply Zquot.Zquot_Zdiv_pos; lia. 
    - lia. 
  }
  rewrite H_div.
  change
    (gamma_val (Vlong (Int64.divu i j)) (tnum_udiv a_pos b_pos)).
  rewrite <- eval_div_u64_vlong.
  apply tnum_udiv_sound.
  - eapply tnum_get_positive_sound; eauto.
  - eapply tnum_get_positive_sound; eauto.
Qed.

Lemma calc_neg_neg_sound: forall a b i j a_neg b_neg res,
  mem_tnum i a -> mem_tnum j b ->
  Int64.signed i < 0 -> Int64.signed j < 0 ->
  tnum_get_negative a = Some a_neg ->
  tnum_get_negative b = Some b_neg ->
  calc_neg_neg_opt (Some a_neg) (Some b_neg) = Some res -> 
  mem_tnum (Int64.divs i j) res.
Proof.
  intros a b i j a_neg b_neg res Hmem_a Hmem_b Hsign_i Hsign_j Hneg_a Hneg_b Hcalc.
  unfold calc_neg_neg_opt in Hcalc.
  destruct (Int64.eq (get_signed_min a_neg) Int64_min_signed && Int64.eq (get_signed_max b_neg) Int64.mone) eqn:Heq.
  - injection Hcalc as <-. apply tnum_unknown_gamma.
  - injection Hcalc as <-.
    unfold mem_tnum. simpl.
    assert (Hmem_a_neg: mem_tnum i a_neg) by (eapply tnum_get_negative_sound; eauto).
    assert (Hmem_b_neg: mem_tnum j b_neg) by (eapply tnum_get_negative_sound; eauto).
    apply Int64.same_bits_eq; intros n Hn.
    rewrite Int64.bits_and by lia.
    rewrite Int64.bits_zero.
    destruct (Int64.testbit (Int64.divs i j) n) eqn:Hbit.
    + rewrite Int64.bits_not by lia.
      unfold Int64_ones, Int64_size.
      rewrite Int64.testbit_repr by auto.
      destruct (Coqlib.zlt n (Z_size_Z (Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))))).
      * rewrite Z.ones_spec_low by lia. auto.
      * exfalso.
        unfold Int64.testbit in Hbit.
        assert (H_bit_false: Z.testbit (Int64.unsigned (Int64.divs i j)) n = false).
        {
          apply Z.testbit_false; try lia.
          assert (H_bound: Int64.unsigned (Int64.divs i j) < 2 ^ n).
          {
            assert (H_le: Int64.unsigned (Int64.divs i j) <= Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))).
            {
              assert (H_i_min: Int64.signed (get_signed_min a_neg) <= Int64.signed i).
              {
                unfold get_signed_min.
                assert (H_ub: Int64.unsigned (fst a_neg) <= Int64.unsigned i).
                {
                  pose proof Hmem_a_neg as Hmem. unfold mem_tnum in Hmem.
                  rewrite <- Hmem. rewrite <- Zland_and.
                  apply land_ub; apply Int64.unsigned_range.
                }
                assert (H_sign: Int64.signed (fst a_neg) < 0).
                { 
                  unfold tnum_get_negative in Hneg_a. destruct a as [v m]. destruct (Int64_msb v) eqn:Hv.
                  - injection Hneg_a as <-. unfold Int64_msb in Hv. rewrite Clt_Zlt_signed in Hv. change (Int64.signed Int64.zero) with 0 in Hv. auto.
                  - destruct (Int64_msb m) eqn:Hm. 
                    + injection Hneg_a as <-. simpl. apply testbit_sign_neg. rewrite Int64.bits_or by lia. 
                      rewrite orb_true_iff. right. unfold Int64_min_signed. change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true. auto.
                    + discriminate. 
                }
                unfold Int64.signed in *. pose proof (Int64.unsigned_range (fst a_neg)).
                pose proof (Int64.unsigned_range i).
                unfold Int64.signed in *. 
                destruct (Coqlib.zlt (Int64.unsigned (fst a_neg)) Int64.half_modulus); 
                destruct (Coqlib.zlt (Int64.unsigned i) Int64.half_modulus); lia.
              }
              assert (H_j_max: Int64.signed j <= Int64.signed (get_signed_max b_neg)).
              {
                unfold get_signed_max. 
                assert (H_or_eq: Int64.or (fst b_neg) (snd b_neg) = Int64.or j (snd b_neg)).
                { 
                  pose proof Hmem_b_neg as Hmem. unfold mem_tnum in Hmem. rewrite <- Hmem. apply Int64.same_bits_eq. intros n0 Hn0.
                  rewrite !Int64.bits_or, Int64.bits_and, Int64.bits_not by auto. destruct (Int64.testbit j n0), (Int64.testbit (snd b_neg) n0); auto. 
                }
                rewrite H_or_eq. 
                
                assert (Hlor_j: Int64.unsigned j <= Int64.unsigned (Int64.or j (snd b_neg))).
                {
                  assert (H_not_or: Int64.not (Int64.or j (snd b_neg)) = Int64.and (Int64.not j) (Int64.not (snd b_neg))).
                  { apply Int64.same_bits_eq; intros n0 Hn0.
                    rewrite Int64.bits_not, Int64.bits_and, !Int64.bits_not, Int64.bits_or by auto.
                    destruct (Int64.testbit j n0), (Int64.testbit (snd b_neg) n0); auto. }
                  
                  pose proof (Int64.unsigned_not j) as Hnot_j.
                  pose proof (Int64.unsigned_not (Int64.or j (snd b_neg))) as Hnot_or.
                  
                  rewrite H_not_or in Hnot_or. 
                  rewrite <- Zland_and in Hnot_or.
                  
                  pose proof (land_ub (Int64.unsigned (Int64.not j)) (Int64.unsigned (Int64.not (snd b_neg)))).
                  pose proof (Int64.unsigned_range (Int64.not j)).
                  pose proof (Int64.unsigned_range (Int64.not (snd b_neg))).
                  lia.
                }

                assert (H_sign: Int64.signed (Int64.or j (snd b_neg)) < 0).
                { apply testbit_sign_neg. rewrite Int64.bits_or by lia. apply testbit_sign_neg in Hsign_j. rewrite Hsign_j. auto. }
                
                unfold Int64.signed in *.
                pose proof (Int64.unsigned_range j).
                pose proof (Int64.unsigned_range (Int64.or j (snd b_neg))).
                
                unfold Int64.signed in *.
                destruct (Coqlib.zlt (Int64.unsigned j) Int64.half_modulus); 
                destruct (Coqlib.zlt (Int64.unsigned (Int64.or j (snd b_neg))) Int64.half_modulus); 
                lia.
              }
              assert (H_j_max_neg: Int64.signed (get_signed_max b_neg) < 0).
              {
                unfold get_signed_max.
                assert (H_or_eq: Int64.or (fst b_neg) (snd b_neg) = Int64.or j (snd b_neg)).
                { 
                  pose proof Hmem_b_neg as Hmem. unfold mem_tnum in Hmem. rewrite <- Hmem. apply Int64.same_bits_eq. intros n0 Hn0.
                  rewrite !Int64.bits_or, Int64.bits_and, Int64.bits_not by auto. destruct (Int64.testbit j n0), (Int64.testbit (snd b_neg) n0); auto. 
                }
                rewrite H_or_eq.
                apply testbit_sign_neg. rewrite Int64.bits_or by lia. 
                apply testbit_sign_neg in Hsign_j. rewrite Hsign_j. auto.
              }
              assert (H_div_mono: forall n1 d1 n2 d2, 0 <= n1 <= n2 -> 0 < d2 <= d1 -> n1 / d1 <= n2 / d2).
              {
                intros n1 d1 n2 d2 Hnum Hden.
                apply Z.le_trans with (m := n2 / d1).
                - apply Z.div_le_mono; lia.
                - apply Z.div_le_compat_l; lia.
              }

              assert (H_neg_unsigned: forall x, Int64.signed x < 0 -> Int64.unsigned (Int64.neg x) = - Int64.signed x).
              {
                intros x Hx. 
                pose proof (Int64.unsigned_range x).
                unfold Int64.signed in *.
                destruct (Coqlib.zlt (Int64.unsigned x) Int64.half_modulus); try lia. 
                unfold Int64.neg. rewrite Int64.unsigned_repr_eq.
                replace (- Int64.unsigned x) with (Int64.modulus - Int64.unsigned x + (-1) * Int64.modulus) by lia.
                rewrite Z.mod_add by (change Int64.modulus with 18446744073709551616; lia).
                rewrite Z.mod_small.
                - lia.
                - change Int64.modulus with 18446744073709551616 in *.
                  change Int64.half_modulus with 9223372036854775808 in *.
                  lia.
              }

              assert (H_i_min_neg: Int64.signed (get_signed_min a_neg) < 0) by lia.
              
              assert (H_divs_i_j: Int64.divs i j = Int64.divu (Int64.neg i) (Int64.neg j)).
              { apply Int64_divs_eq; rewrite Clt_Zlt_signed; change (Int64.signed Int64.zero) with 0; lia. }
              
              assert (H_divs_ab: Int64.divs (get_signed_min a_neg) (get_signed_max b_neg) = Int64.divu (Int64.neg (get_signed_min a_neg)) (Int64.neg (get_signed_max b_neg))).
              { apply Int64_divs_eq; rewrite Clt_Zlt_signed; change (Int64.signed Int64.zero) with 0; lia. }
              
              rewrite H_divs_i_j, H_divs_ab. 
              unfold Int64.divu.
              
              rewrite !H_neg_unsigned by auto.
              
              assert (H_repr_div: forall x y, 0 <= x <= Int64.max_unsigned -> 0 < y -> Int64.unsigned (Int64.repr (x / y)) = x / y).
              {
                intros x y Hx Hy. apply Int64.unsigned_repr.
                split.
                - apply Z.div_pos; lia.
                - apply Z.le_trans with (m := x / 1).
                  + apply Z.div_le_compat_l; lia.
                  + rewrite Zdiv_1_r. lia.
              }
      
              pose proof (Int64.signed_range i).
              pose proof (Int64.signed_range j).
              pose proof (Int64.signed_range (get_signed_min a_neg)).
              pose proof (Int64.signed_range (get_signed_max b_neg)).
              
              change Int64.max_unsigned with 18446744073709551615 in *.
              change Int64.min_signed with (-9223372036854775808) in *.
              change Int64.max_signed with 9223372036854775807 in *.
              
              rewrite !H_repr_div by lia.
              
              apply H_div_mono; lia.
            }
            
            apply Z.le_lt_trans with (m := Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))).
            - apply H_le.
            - assert (H_size_prop: Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg)) < 2 ^ (Z_size_Z (Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))))).
              {
                unfold Z_size_Z.
                destruct (Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))) eqn:Hval.
                - simpl. lia.
               - pose proof (Z.log2_spec (Z.pos p) eq_refl) as Hlog.
                rewrite Z.abs_eq by lia. 
                replace (Z.log2 (Z.pos p) + 1) with (Z.succ (Z.log2 (Z.pos p))) by lia.
                lia.
                - pose proof (Int64.unsigned_range (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))).
                  lia.
              }
              apply Z.lt_le_trans with (m := 2 ^ (Z_size_Z (Int64.unsigned (Int64.divs (get_signed_min a_neg) (get_signed_max b_neg))))).
              + apply H_size_prop.
              + apply Z.pow_le_mono_r; lia.
          }
          rewrite Z.div_small; try lia.
          split.
          -- apply Int64_unsigned_ge_0.
          -- apply H_bound.
        }
        rewrite H_bit_false in Hbit.
        discriminate Hbit.
    + reflexivity.
Qed.

Lemma calc_neg_pos_sound: forall a b i j a_neg b_pos res,
  mem_tnum i a -> mem_tnum j b ->
  Int64.signed i < 0 -> Int64.signed j >= 0 ->
  tnum_get_negative a = Some a_neg ->
  tnum_get_positive b = Some b_pos ->
  calc_neg_pos_opt (Some a_neg) (Some b_pos) = Some res -> 
  mem_tnum (Int64.divs i j) res.
Proof.
  intros a b i j a_neg b_pos res Hmem_a Hmem_b Hsign_i Hsign_j Hneg_a Hpos_b Hcalc.
  
  Ltac msb_to_testbit H :=
    unfold Int64_msb in H;
    (rewrite Clt_Zlt_signed in H || rewrite Clt_Zlt_signed_false in H);
    change (Int64.signed Int64.zero) with 0 in H;
    (apply testbit_sign_neg in H || apply testbit_sign_pos in H).

  unfold calc_neg_pos_opt in Hcalc.
  destruct (Int64.ltu (get_signed_max b_pos) (Int64.neg (get_signed_max a_neg))) eqn:Hltu.
  - injection Hcalc as <-.
    unfold mem_tnum; simpl.
    apply Int64.same_bits_eq; intros n Hn.
    rewrite !Int64.bits_and by lia.
    rewrite !Int64.bits_not by lia.
    unfold Int64_ones, Int64_size.
    rewrite !Int64.testbit_repr by auto.
    
    match goal with
    | |- context [ Z.ones (Z_size_Z (Int64.unsigned ?X)) ] => set (min_val := X) in *
    end.
    
    assert (Hzsize: 0 <= Z_size_Z (Int64.unsigned min_val)).
    { apply Z_size_range_Int64. pose proof (Int64.unsigned_range min_val). unfold Int64.max_unsigned; lia. }
    
    destruct (Coqlib.zlt n (Z_size_Z (Int64.unsigned min_val))) as [Hlt | Hge].
    + rewrite !Z.ones_spec_low by lia.
      destruct (Int64.testbit (Int64.divs i j) n); reflexivity.
    + rewrite !Z.ones_spec_high by lia.
      exfalso.

      assert (H_a_neg_max_neg: Int64.signed (get_signed_max a_neg) < 0).
      {
        unfold get_signed_max, tnum_get_negative in *.
        destruct a as [v m]. destruct (Int64_msb v) eqn:Hv.
        - injection Hneg_a as <-. simpl. apply testbit_sign_neg.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). msb_to_testbit Hv. rewrite Hv. auto.
        - destruct (Int64_msb m) eqn:Hm.
          + injection Hneg_a as <-. simpl. apply testbit_sign_neg.
            rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia).
            unfold Int64_min_signed.
            change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
            destruct (Int64.testbit v (Int64.zwordsize - 1)); auto.
          + discriminate.
      }

      assert (H_b_pos_max_pos: 0 <= Int64.signed (get_signed_max b_pos)).
      {
        unfold get_signed_max, tnum_get_positive in *.
        destruct b as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
        destruct (Int64_msb m) eqn:Hm.
        - injection Hpos_b as <-. simpl. apply testbit_sign_pos.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia).
          rewrite !Int64.bits_and by (change Int64.zwordsize with 64; lia).
          unfold Int64_min_signed.
          change (Int64.testbit (Int64.not (Int64.repr Int64.min_signed)) (Int64.zwordsize - 1)) with false.
          rewrite andb_false_r. rewrite orb_false_r. msb_to_testbit Hv. exact Hv.
        - injection Hpos_b as <-. simpl. apply testbit_sign_pos.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). msb_to_testbit Hv. msb_to_testbit Hm. rewrite Hv, Hm. auto.
      }

      assert (H_min_le_max_a: Int64.signed (get_signed_min a_neg) <= Int64.signed (get_signed_max a_neg)).
      {
        unfold get_signed_min, get_signed_max.
        assert (H_not_or: Int64.not (Int64.or (fst a_neg) (snd a_neg)) = Int64.and (Int64.not (fst a_neg)) (Int64.not (snd a_neg))).
        { apply Int64.same_bits_eq; intros n0 Hn0.
          rewrite Int64.bits_not, Int64.bits_and, !Int64.bits_not, !Int64.bits_or by auto.
          destruct (Int64.testbit (fst a_neg) n0), (Int64.testbit (snd a_neg) n0); auto. }
        pose proof (Int64.unsigned_not (fst a_neg)) as Hnot_f.
        pose proof (Int64.unsigned_not (Int64.or (fst a_neg) (snd a_neg))) as Hnot_or.
        rewrite H_not_or in Hnot_or. rewrite <- Zland_and in Hnot_or.
        
        assert (H_pos1: 0 <= Int64.unsigned (Int64.not (fst a_neg))) by (pose proof (Int64.unsigned_range (Int64.not (fst a_neg))); lia).
        assert (H_pos2: 0 <= Int64.unsigned (Int64.not (snd a_neg))) by (pose proof (Int64.unsigned_range (Int64.not (snd a_neg))); lia).
        pose proof (land_ub (Int64.unsigned (Int64.not (fst a_neg))) (Int64.unsigned (Int64.not (snd a_neg))) H_pos1 H_pos2).

        unfold Int64.signed.
        pose proof (Int64.unsigned_range (fst a_neg)).
        pose proof (Int64.unsigned_range (Int64.or (fst a_neg) (snd a_neg))).
        assert (H_sign_min: Int64.signed (fst a_neg) < 0).
        {
          unfold tnum_get_negative in Hneg_a.
          destruct a as [v m]. destruct (Int64_msb v) eqn:Hv.
          - injection Hneg_a as <-. simpl. apply testbit_sign_neg. msb_to_testbit Hv. exact Hv.
          - destruct (Int64_msb m) eqn:Hm.
            + injection Hneg_a as <-. simpl. apply testbit_sign_neg.
              rewrite !Int64.bits_or by lia. unfold Int64_min_signed.
              change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
              destruct (Int64.testbit v (Int64.zwordsize - 1)); auto.
            + discriminate.
        }
        apply testbit_sign_neg in H_sign_min.
        assert (H_msb_f: Int64.testbit (fst a_neg) (Int64.zwordsize - 1) = true) by exact H_sign_min.
        assert (H_msb_or: Int64.testbit (Int64.or (fst a_neg) (snd a_neg)) (Int64.zwordsize - 1) = true).
        { rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). rewrite H_msb_f. apply orb_true_l. }
        apply testbit_sign_neg in H_msb_f. apply testbit_sign_neg in H_msb_or.
        
        unfold Int64.signed in *.
        destruct (Coqlib.zlt (Int64.unsigned (fst a_neg)) Int64.half_modulus);
        destruct (Coqlib.zlt (Int64.unsigned (Int64.or (fst a_neg) (snd a_neg))) Int64.half_modulus);
        lia.
      }

      assert (H_min_le_max_b: Int64.signed (get_signed_min b_pos) <= Int64.signed (get_signed_max b_pos)).
      {
        unfold get_signed_min, get_signed_max.
        assert (H_not_or: Int64.not (Int64.or (fst b_pos) (snd b_pos)) = Int64.and (Int64.not (fst b_pos)) (Int64.not (snd b_pos))).
        { apply Int64.same_bits_eq; intros n0 Hn0.
          rewrite Int64.bits_not, Int64.bits_and, !Int64.bits_not, !Int64.bits_or by auto.
          destruct (Int64.testbit (fst b_pos) n0), (Int64.testbit (snd b_pos) n0); auto. }
        pose proof (Int64.unsigned_not (fst b_pos)) as Hnot_f.
        pose proof (Int64.unsigned_not (Int64.or (fst b_pos) (snd b_pos))) as Hnot_or.
        rewrite H_not_or in Hnot_or. rewrite <- Zland_and in Hnot_or.
        
        assert (H_pos1: 0 <= Int64.unsigned (Int64.not (fst b_pos))) by (pose proof (Int64.unsigned_range (Int64.not (fst b_pos))); lia).
        assert (H_pos2: 0 <= Int64.unsigned (Int64.not (snd b_pos))) by (pose proof (Int64.unsigned_range (Int64.not (snd b_pos))); lia).
        pose proof (land_ub (Int64.unsigned (Int64.not (fst b_pos))) (Int64.unsigned (Int64.not (snd b_pos))) H_pos1 H_pos2).

        unfold Int64.signed.
        pose proof (Int64.unsigned_range (fst b_pos)).
        pose proof (Int64.unsigned_range (Int64.or (fst b_pos) (snd b_pos))).
        
        assert (H_sign_min: 0 <= Int64.signed (fst b_pos)).
        {
          unfold tnum_get_positive in Hpos_b.
          destruct b as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
          destruct (Int64_msb m) eqn:Hm.
          - injection Hpos_b as <-. simpl. apply testbit_sign_pos. msb_to_testbit Hv. exact Hv.
          - injection Hpos_b as <-. simpl. apply testbit_sign_pos. msb_to_testbit Hv. exact Hv.
        }
        apply testbit_sign_pos in H_sign_min.
        assert (H_msb_f: Int64.testbit (fst b_pos) (Int64.zwordsize - 1) = false) by exact H_sign_min.
        
        assert (H_msb_or: Int64.testbit (Int64.or (fst b_pos) (snd b_pos)) (Int64.zwordsize - 1) = false).
        { 
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). rewrite H_msb_f. 
          unfold tnum_get_positive in Hpos_b.
          destruct b as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
          destruct (Int64_msb m) eqn:Hm.
          - injection Hpos_b as <-. cbv [snd]. rewrite !Int64.bits_and by (change Int64.zwordsize with 64; lia). unfold Int64_min_signed.
            change (Int64.testbit (Int64.not (Int64.repr Int64.min_signed)) (Int64.zwordsize - 1)) with false.
            rewrite andb_false_r. reflexivity.
          - injection Hpos_b as <-. cbv [snd]. msb_to_testbit Hm. rewrite Hm. reflexivity.
        }
        apply testbit_sign_pos in H_msb_f. apply testbit_sign_pos in H_msb_or.
        
        unfold Int64.signed in *.
        destruct (Coqlib.zlt (Int64.unsigned (fst b_pos)) Int64.half_modulus);
        destruct (Coqlib.zlt (Int64.unsigned (Int64.or (fst b_pos) (snd b_pos))) Int64.half_modulus);
        lia.
      }

      assert (H_ltu_math: Int64.signed (get_signed_max b_pos) < - Int64.signed (get_signed_max a_neg)).
      {
        unfold Int64.ltu in Hltu.
        destruct (Coqlib.zlt _ _) as [Hlt_ltu | Hge_ltu] in Hltu; [|discriminate].
        
        assert (H_uns_b: Int64.unsigned (get_signed_max b_pos) = Int64.signed (get_signed_max b_pos)).
        { unfold Int64.signed in *.
          pose proof (Int64.unsigned_range (get_signed_max b_pos)).
          destruct (Coqlib.zlt (Int64.unsigned (get_signed_max b_pos)) Int64.half_modulus); lia. }
          
        assert (H_uns_a: Int64.unsigned (Int64.neg (get_signed_max a_neg)) = - Int64.signed (get_signed_max a_neg)).
        { unfold Int64.neg. rewrite Int64.unsigned_repr_eq.
          assert (H_a_uns: Int64.unsigned (get_signed_max a_neg) = Int64.signed (get_signed_max a_neg) + Int64.modulus).
          { unfold Int64.signed in *.
            pose proof (Int64.unsigned_range (get_signed_max a_neg)).
            destruct (Coqlib.zlt (Int64.unsigned (get_signed_max a_neg)) Int64.half_modulus); lia. }
          rewrite H_a_uns.
          replace (- (Int64.signed (get_signed_max a_neg) + Int64.modulus)) with
                  (- Int64.signed (get_signed_max a_neg) + (-1) * Int64.modulus) by lia.
          rewrite Z.mod_add by (change Int64.modulus with 18446744073709551616; lia).
          rewrite Z.mod_small.
          - lia.
          - pose proof (Int64.signed_range (get_signed_max a_neg)).
            change Int64.min_signed with (-9223372036854775808) in *.
            change Int64.max_signed with 9223372036854775807 in *.
            change Int64.modulus with 18446744073709551616. lia. }
        rewrite H_uns_b, H_uns_a in Hlt_ltu. lia.
      }

      assert (H_a_neg_min_neg: Int64.signed (get_signed_min a_neg) < 0) by lia.

      assert (H_min_val_neg: Int64.signed min_val < 0).
      {
        unfold min_val.
        destruct (Int64.eq (get_signed_min b_pos) Int64.zero) eqn:E_b0.
        - lia.
        - assert (H_b0_neq: Int64.signed (get_signed_min b_pos) <> 0).
          { intro HF.
            assert (H_uns: Int64.unsigned (get_signed_min b_pos) = 0).
            { unfold Int64.signed in HF. 
              pose proof (Int64.unsigned_range (get_signed_min b_pos)). 
              destruct (Coqlib.zlt (Int64.unsigned (get_signed_min b_pos)) Int64.half_modulus); lia. }
            rewrite Int64_eq_unsigned in E_b0. change (Int64.unsigned Int64.zero) with 0 in E_b0.
            rewrite H_uns in E_b0. simpl in E_b0. discriminate.
          }
          assert (H_b_min_pos: 0 <= Int64.signed (get_signed_min b_pos)).
          {
            unfold get_signed_min, tnum_get_positive in *.
            destruct b as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
            destruct (Int64_msb m) eqn:Hm.
            - injection Hpos_b as <-. simpl. apply testbit_sign_pos. msb_to_testbit Hv. exact Hv.
            - injection Hpos_b as <-. simpl. apply testbit_sign_pos. msb_to_testbit Hv. exact Hv.
          }
          unfold Int64.divs.
          assert (H_bounds: Int64.min_signed <= Z.quot (Int64.signed (get_signed_min a_neg)) (Int64.signed (get_signed_min b_pos)) < 0).
          {
            split.
            - assert (H_Q_bound: Int64.signed (get_signed_min a_neg) <= Z.quot (Int64.signed (get_signed_min a_neg)) (Int64.signed (get_signed_min b_pos))).
              {
                 replace (Int64.signed (get_signed_min a_neg)) with (- (- Int64.signed (get_signed_min a_neg))) by lia.
                 rewrite Z.quot_opp_l by lia.
                 assert (Hle: Z.quot (- Int64.signed (get_signed_min a_neg)) (Int64.signed (get_signed_min b_pos)) <= - Int64.signed (get_signed_min a_neg)).
                 {
                    rewrite Z.quot_div_nonneg by lia.
                    destruct (Z.eq_dec (Int64.signed (get_signed_min b_pos)) 1).
                    - rewrite e. rewrite Z.div_1_r. lia.
                    - apply Z.div_le_upper_bound; try lia.
                      assert (H_c: Int64.signed (get_signed_min b_pos) >= 1) by lia.
                      assert (H_a: - Int64.signed (get_signed_min a_neg) >= 0) by lia.
                      assert (H_ac: - Int64.signed (get_signed_min a_neg) * 1 <= - Int64.signed (get_signed_min a_neg) * Int64.signed (get_signed_min b_pos)).
                      { apply Z.mul_le_mono_nonneg_l; lia. }
                      lia.
                 }
                 lia.
              }
              pose proof (Int64.signed_range (get_signed_min a_neg)). lia.
            - assert (H_neg_div: forall x y, x <= - y -> y > 0 -> Z.quot x y < 0).
              {
                intros x y Hxy Hy.
                replace x with (- (-x)) by lia.
                rewrite Z.quot_opp_l by lia.
                assert (Hpos: 0 < Z.quot (- x) y).
                { apply Z.quot_str_pos; lia. }
                lia.
              }
              apply H_neg_div; lia.
          }
          rewrite Int64.signed_repr.
          + lia.
          + pose proof (Int64.signed_range (get_signed_min a_neg)).
            change Int64.min_signed with (-9223372036854775808) in *.
            change Int64.max_signed with 9223372036854775807 in *.
            lia.
      }

      apply testbit_sign_neg in H_min_val_neg.
      assert (H_uns_ge: Int64.unsigned min_val >= 2^63).
      {
         unfold Int64.testbit in H_min_val_neg.
         assert (H_bit: Z.testbit (Int64.unsigned min_val) 63 = true) by (change (Int64.zwordsize - 1) with 63 in H_min_val_neg; exact H_min_val_neg).
         destruct (Z.lt_ge_cases (Int64.unsigned min_val) (2^63)) as [Hlt_bound | Hge_bound].
         - assert (H_false: Z.testbit (Int64.unsigned min_val) 63 = false).
           { apply Z.testbit_false; pose proof (Int64.unsigned_range min_val); lia. }
           rewrite H_false in H_bit. discriminate.
         - lia.
      }
      
      assert (H_size_64: Z_size_Z (Int64.unsigned min_val) = 64).
      {
         unfold Z_size_Z.
         destruct (Int64.unsigned min_val) eqn:Euns.
         - lia.
         - rewrite Z.abs_eq by lia.
           assert (Z.log2 (Z.pos p) = 63).
           { apply Z.log2_unique. 
             - lia.
             - pose proof (Int64.unsigned_range min_val) as H_range.
               rewrite Euns in H_range.
               change Int64.modulus with 18446744073709551616%Z in H_range.
               replace (2 ^ 63)%Z with 9223372036854775808%Z in H_uns_ge by reflexivity.
               replace (2 ^ 63)%Z with 9223372036854775808%Z by reflexivity.
               replace (2 ^ Z.succ 63)%Z with 18446744073709551616%Z by reflexivity.
               lia. }
           lia.
         - lia.
      }
      rewrite H_size_64 in Hge. change Int64.zwordsize with 64 in Hn. lia.

  - injection Hcalc as <-.
    apply tnum_unknown_gamma.
Qed.

Lemma calc_pos_neg_sound: forall a b i j a_pos b_neg res,
  mem_tnum i a -> mem_tnum j b ->
  Int64.signed i >= 0 -> Int64.signed j < 0 ->
  tnum_get_positive a = Some a_pos ->
  tnum_get_negative b = Some b_neg ->
  calc_pos_neg_opt (Some a_pos) (Some b_neg) = Some res -> 
  mem_tnum (Int64.divs i j) res.
Proof.
  intros a b i j a_pos b_neg res Hmem_a Hmem_b Hsign_i Hsign_j Hpos_a Hneg_b Hcalc.
  
  Ltac msb_to_testbit2 H :=
    unfold Int64_msb in H;
    (rewrite Clt_Zlt_signed in H || rewrite Clt_Zlt_signed_false in H);
    change (Int64.signed Int64.zero) with 0 in H;
    (apply testbit_sign_neg in H || apply testbit_sign_pos in H).

  unfold calc_pos_neg_opt in Hcalc.
  destruct (Int64.ltu (Int64.neg (get_signed_min b_neg)) (get_signed_min a_pos)) eqn:Hltu.
  - injection Hcalc as <-.
    unfold mem_tnum; simpl.
    apply Int64.same_bits_eq; intros n Hn.
    rewrite !Int64.bits_and by lia.
    rewrite !Int64.bits_not by lia.
    unfold Int64_ones, Int64_size.
    rewrite !Int64.testbit_repr by auto.
    
    match goal with
    | |- context [ Z.ones (Z_size_Z (Int64.unsigned ?X)) ] => set (min_val := X) in *
    end.
    
    assert (Hzsize: 0 <= Z_size_Z (Int64.unsigned min_val)).
    { apply Z_size_range_Int64. pose proof (Int64.unsigned_range min_val). unfold Int64.max_unsigned; lia. }

    destruct (Coqlib.zlt n (Z_size_Z (Int64.unsigned min_val))) as [Hlt | Hge].
    + rewrite !Z.ones_spec_low by lia.
      destruct (Int64.testbit (Int64.divs i j) n); reflexivity.
    + rewrite !Z.ones_spec_high by lia.
      exfalso.

      assert (H_a_pos_max_pos: 0 <= Int64.signed (get_signed_max a_pos)).
      {
        unfold get_signed_max, tnum_get_positive in *.
        destruct a as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
        destruct (Int64_msb m) eqn:Hm.
        - injection Hpos_a as <-. simpl. apply testbit_sign_pos.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia).
          rewrite !Int64.bits_and by (change Int64.zwordsize with 64; lia).
          unfold Int64_min_signed.
          change (Int64.testbit (Int64.not (Int64.repr Int64.min_signed)) (Int64.zwordsize - 1)) with false.
          rewrite andb_false_r. rewrite orb_false_r. msb_to_testbit2 Hv. exact Hv.
        - injection Hpos_a as <-. simpl. apply testbit_sign_pos.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). msb_to_testbit2 Hv. msb_to_testbit2 Hm. rewrite Hv, Hm. auto.
      }

      assert (H_b_neg_max_neg: Int64.signed (get_signed_max b_neg) < 0).
      {
        unfold get_signed_max, tnum_get_negative in *.
        destruct b as [v m]. destruct (Int64_msb v) eqn:Hv.
        - injection Hneg_b as <-. simpl. apply testbit_sign_neg.
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). msb_to_testbit2 Hv. rewrite Hv. auto.
        - destruct (Int64_msb m) eqn:Hm.
          + injection Hneg_b as <-. simpl. apply testbit_sign_neg.
            rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia).
            unfold Int64_min_signed.
            change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
            destruct (Int64.testbit v (Int64.zwordsize - 1)); auto.
          + discriminate.
      }

      assert (H_min_le_max_b: Int64.signed (get_signed_min b_neg) <= Int64.signed (get_signed_max b_neg)).
      {
        unfold get_signed_min, get_signed_max.
        assert (H_not_or: Int64.not (Int64.or (fst b_neg) (snd b_neg)) = Int64.and (Int64.not (fst b_neg)) (Int64.not (snd b_neg))).
        { apply Int64.same_bits_eq; intros n0 Hn0.
          rewrite Int64.bits_not, Int64.bits_and, !Int64.bits_not, !Int64.bits_or by auto.
          destruct (Int64.testbit (fst b_neg) n0), (Int64.testbit (snd b_neg) n0); auto. }
        pose proof (Int64.unsigned_not (fst b_neg)) as Hnot_f.
        pose proof (Int64.unsigned_not (Int64.or (fst b_neg) (snd b_neg))) as Hnot_or.
        rewrite H_not_or in Hnot_or. rewrite <- Zland_and in Hnot_or.
        
        assert (H_pos1: 0 <= Int64.unsigned (Int64.not (fst b_neg))) by (pose proof (Int64.unsigned_range (Int64.not (fst b_neg))); lia).
        assert (H_pos2: 0 <= Int64.unsigned (Int64.not (snd b_neg))) by (pose proof (Int64.unsigned_range (Int64.not (snd b_neg))); lia).
        pose proof (land_ub (Int64.unsigned (Int64.not (fst b_neg))) (Int64.unsigned (Int64.not (snd b_neg))) H_pos1 H_pos2).

        unfold Int64.signed.
        pose proof (Int64.unsigned_range (fst b_neg)).
        pose proof (Int64.unsigned_range (Int64.or (fst b_neg) (snd b_neg))).
        assert (H_sign_min: Int64.signed (fst b_neg) < 0).
        {
          unfold tnum_get_negative in Hneg_b.
          destruct b as [v m]. destruct (Int64_msb v) eqn:Hv.
          - injection Hneg_b as <-. simpl. apply testbit_sign_neg. msb_to_testbit2 Hv. exact Hv.
          - destruct (Int64_msb m) eqn:Hm.
            + injection Hneg_b as <-. simpl. apply testbit_sign_neg.
              rewrite !Int64.bits_or by lia. unfold Int64_min_signed.
              change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
              rewrite orb_true_r. auto.
            + discriminate.
        }
        apply testbit_sign_neg in H_sign_min.
        assert (H_msb_f: Int64.testbit (fst b_neg) (Int64.zwordsize - 1) = true) by exact H_sign_min.
        assert (H_msb_or: Int64.testbit (Int64.or (fst b_neg) (snd b_neg)) (Int64.zwordsize - 1) = true).
        { rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). rewrite H_msb_f. apply orb_true_l. }
        apply testbit_sign_neg in H_msb_f. apply testbit_sign_neg in H_msb_or.
        
        unfold Int64.signed in *.
        destruct (Coqlib.zlt (Int64.unsigned (fst b_neg)) Int64.half_modulus);
        destruct (Coqlib.zlt (Int64.unsigned (Int64.or (fst b_neg) (snd b_neg))) Int64.half_modulus);
        lia.
      }
      
      assert (H_min_le_max_a: Int64.signed (get_signed_min a_pos) <= Int64.signed (get_signed_max a_pos)).
      {
        unfold get_signed_min, get_signed_max.
        assert (H_not_or: Int64.not (Int64.or (fst a_pos) (snd a_pos)) = Int64.and (Int64.not (fst a_pos)) (Int64.not (snd a_pos))).
        { apply Int64.same_bits_eq; intros n0 Hn0.
          rewrite Int64.bits_not, Int64.bits_and, !Int64.bits_not, !Int64.bits_or by auto.
          destruct (Int64.testbit (fst a_pos) n0), (Int64.testbit (snd a_pos) n0); auto. }
        pose proof (Int64.unsigned_not (fst a_pos)) as Hnot_f.
        pose proof (Int64.unsigned_not (Int64.or (fst a_pos) (snd a_pos))) as Hnot_or.
        rewrite H_not_or in Hnot_or. rewrite <- Zland_and in Hnot_or.
        
        assert (H_pos1: 0 <= Int64.unsigned (Int64.not (fst a_pos))) by (pose proof (Int64.unsigned_range (Int64.not (fst a_pos))); lia).
        assert (H_pos2: 0 <= Int64.unsigned (Int64.not (snd a_pos))) by (pose proof (Int64.unsigned_range (Int64.not (snd a_pos))); lia).
        pose proof (land_ub (Int64.unsigned (Int64.not (fst a_pos))) (Int64.unsigned (Int64.not (snd a_pos))) H_pos1 H_pos2).

        unfold Int64.signed.
        pose proof (Int64.unsigned_range (fst a_pos)).
        pose proof (Int64.unsigned_range (Int64.or (fst a_pos) (snd a_pos))).
        
        assert (H_sign_min: 0 <= Int64.signed (fst a_pos)).
        {
          unfold tnum_get_positive in Hpos_a.
          destruct a as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
          destruct (Int64_msb m) eqn:Hm.
          - injection Hpos_a as <-. simpl. apply testbit_sign_pos. msb_to_testbit2 Hv. exact Hv.
          - injection Hpos_a as <-. simpl. apply testbit_sign_pos. msb_to_testbit2 Hv. exact Hv.
        }
        apply testbit_sign_pos in H_sign_min.
        assert (H_msb_f: Int64.testbit (fst a_pos) (Int64.zwordsize - 1) = false) by exact H_sign_min.
        
        assert (H_msb_or: Int64.testbit (Int64.or (fst a_pos) (snd a_pos)) (Int64.zwordsize - 1) = false).
        { 
          rewrite !Int64.bits_or by (change Int64.zwordsize with 64; lia). rewrite H_msb_f. 
          unfold tnum_get_positive in Hpos_a.
          destruct a as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
          destruct (Int64_msb m) eqn:Hm.
          - injection Hpos_a as <-. cbv [snd]. rewrite !Int64.bits_and by (change Int64.zwordsize with 64; lia). unfold Int64_min_signed.
            change (Int64.testbit (Int64.not (Int64.repr Int64.min_signed)) (Int64.zwordsize - 1)) with false.
            rewrite andb_false_r. reflexivity.
          - injection Hpos_a as <-. cbv [snd]. msb_to_testbit2 Hm. rewrite Hm. reflexivity.
        }
        apply testbit_sign_pos in H_msb_f. apply testbit_sign_pos in H_msb_or.
        
        unfold Int64.signed in *.
        destruct (Coqlib.zlt (Int64.unsigned (fst a_pos)) Int64.half_modulus);
        destruct (Coqlib.zlt (Int64.unsigned (Int64.or (fst a_pos) (snd a_pos))) Int64.half_modulus);
        lia.
      }
      
      assert (H_b_neg_min_neg: Int64.signed (get_signed_min b_neg) < 0) by lia.

      assert (H_a_pos_min_pos: 0 <= Int64.signed (get_signed_min a_pos)).
      {
        unfold get_signed_min, tnum_get_positive in *.
        destruct a as [v m]. destruct (Int64_msb v) eqn:Hv; try discriminate.
        destruct (Int64_msb m) eqn:Hm.
        - injection Hpos_a as <-. simpl. apply testbit_sign_pos. msb_to_testbit2 Hv. exact Hv.
        - injection Hpos_a as <-. simpl. apply testbit_sign_pos. msb_to_testbit2 Hv. exact Hv.
      }

      assert (H_ltu_math: - Int64.signed (get_signed_min b_neg) < Int64.signed (get_signed_min a_pos)).
      {
        unfold Int64.ltu in Hltu.
        destruct (Coqlib.zlt _ _) as [Hlt_ltu | Hge_ltu] in Hltu; [|discriminate].
        
        assert (H_uns_b: Int64.unsigned (Int64.neg (get_signed_min b_neg)) = - Int64.signed (get_signed_min b_neg)).
        { unfold Int64.neg. rewrite Int64.unsigned_repr_eq.
          assert (H_b_uns: Int64.unsigned (get_signed_min b_neg) = Int64.signed (get_signed_min b_neg) + Int64.modulus).
          { unfold Int64.signed in *. 
            pose proof (Int64.unsigned_range (get_signed_min b_neg)).
            destruct (Coqlib.zlt (Int64.unsigned (get_signed_min b_neg)) Int64.half_modulus); lia. }
          rewrite H_b_uns.
          replace (- (Int64.signed (get_signed_min b_neg) + Int64.modulus)) with
                  (- Int64.signed (get_signed_min b_neg) + -1 * Int64.modulus)%Z by lia.
          rewrite Z.mod_add by (change Int64.modulus with 18446744073709551616%Z; lia).
          rewrite Z.mod_small.
          - lia.
          - pose proof (Int64.signed_range (get_signed_min b_neg)).
            change Int64.min_signed with (-9223372036854775808%Z) in *.
            change Int64.max_signed with 9223372036854775807%Z in *.
            change Int64.modulus with 18446744073709551616%Z. lia. }
            
        assert (H_uns_a: Int64.unsigned (get_signed_min a_pos) = Int64.signed (get_signed_min a_pos)).
        { unfold Int64.signed in *.
          pose proof (Int64.unsigned_range (get_signed_min a_pos)).
          destruct (Coqlib.zlt (Int64.unsigned (get_signed_min a_pos)) Int64.half_modulus); lia. }
        rewrite H_uns_b, H_uns_a in Hlt_ltu. lia.
      }

      assert (H_min_val_neg: Int64.signed min_val < 0).
      {
        unfold min_val.
        unfold Int64.divs.
        assert (H_a_pos_strict: Int64.signed (get_signed_max a_pos) > 0) by lia.
        assert (H_b_max_neg1: Int64.signed (get_signed_max b_neg) <= -1) by lia.
        assert (H_bounds: Int64.min_signed <= Z.quot (Int64.signed (get_signed_max a_pos)) (Int64.signed (get_signed_max b_neg)) < 0).
        {
          split.
          - assert (H_Q_bound: - Int64.signed (get_signed_max a_pos) <= Z.quot (Int64.signed (get_signed_max a_pos)) (Int64.signed (get_signed_max b_neg))).
            {
               replace (Int64.signed (get_signed_max b_neg)) with (- (- Int64.signed (get_signed_max b_neg))) by lia.
               rewrite Z.quot_opp_r by lia.
               assert (Hle: Z.quot (Int64.signed (get_signed_max a_pos)) (- Int64.signed (get_signed_max b_neg)) <= Int64.signed (get_signed_max a_pos)).
               {
                  rewrite Z.quot_div_nonneg by lia.
                  destruct (Z.eq_dec (- Int64.signed (get_signed_max b_neg)) 1).
                  - lia.
                  - apply Z.div_le_upper_bound; try lia.
                    assert (H_c: - Int64.signed (get_signed_max b_neg) >= 2) by lia.
                    assert (H_ac: Int64.signed (get_signed_max a_pos) * 1 <= Int64.signed (get_signed_max a_pos) * (- Int64.signed (get_signed_max b_neg))).
                    { apply Z.mul_le_mono_nonneg_l; lia. }
                    lia.
               }
               lia.
            }
            pose proof (Int64.signed_range (get_signed_max a_pos)).
            change Int64.min_signed with (-9223372036854775808%Z) in *.
            change Int64.max_signed with 9223372036854775807%Z in *.
            lia.
          - assert (H_neg_div: forall x y, x >= - y -> y <= -1 -> Z.quot x y < 0).
            {
              intros x y Hxy Hy.
              replace y with (- (-y)) by lia.
              rewrite Z.quot_opp_r by lia.
              assert (Hpos: 0 < Z.quot x (- y)).
              { apply Z.quot_str_pos; lia. }
              lia.
            }
            apply H_neg_div; lia.
        }
        rewrite Int64.signed_repr.
        + lia.
        + pose proof (Int64.signed_range (get_signed_max a_pos)).
          change Int64.min_signed with (-9223372036854775808%Z) in *.
          change Int64.max_signed with 9223372036854775807%Z in *.
          lia.
      }

      apply testbit_sign_neg in H_min_val_neg.
      assert (H_uns_ge: Int64.unsigned min_val >= 2^63).
      {
         unfold Int64.testbit in H_min_val_neg.
         assert (H_bit: Z.testbit (Int64.unsigned min_val) 63 = true) by (change (Int64.zwordsize - 1) with 63 in H_min_val_neg; exact H_min_val_neg).
         destruct (Z.lt_ge_cases (Int64.unsigned min_val) (2^63)) as [Hlt_bound | Hge_bound].
         - assert (H_false: Z.testbit (Int64.unsigned min_val) 63 = false).
           { apply Z.testbit_false; pose proof (Int64.unsigned_range min_val); lia. }
           rewrite H_false in H_bit. discriminate.
         - lia.
      }
      
      assert (H_size_64: Z_size_Z (Int64.unsigned min_val) = 64).
      {
         unfold Z_size_Z.
         destruct (Int64.unsigned min_val) eqn:Euns.
         - lia.
         - rewrite Z.abs_eq by lia.
           assert (Z.log2 (Z.pos p) = 63).
           { apply Z.log2_unique. 
             - lia.
             - pose proof (Int64.unsigned_range min_val) as H_range.
               rewrite Euns in H_range.
               change Int64.modulus with 18446744073709551616%Z in H_range.
               replace (2 ^ 63)%Z with 9223372036854775808%Z by reflexivity.
               replace (2 ^ Z.succ 63)%Z with 18446744073709551616%Z by reflexivity.
               lia. }
           lia.
         - lia.
      }
      rewrite H_size_64 in Hge. change Int64.zwordsize with 64 in Hn. lia.

  - injection Hcalc as <-.
    apply tnum_unknown_gamma.
Qed.

Lemma tnum_sdiv_common_sound: forall a b i j,
  mem_tnum i a -> mem_tnum j b ->
  j <> Int64.zero ->
  ~ (i = Int64.repr Int64.min_signed /\ j = Int64.mone) ->
  mem_tnum (Int64.divs i j) (tnum_sdiv_common a b).
Proof.
  intros a b i j Hmem_a Hmem_b Hj_not0 H_not_overflow.
  unfold tnum_sdiv_common.
  
  Ltac kill_none x elem Hmem Hsign Hnone :=
    exfalso;
    (unfold tnum_get_negative in Hnone || unfold tnum_get_positive in Hnone);
    destruct x as [v m]; 
    destruct (Int64_msb v) eqn:Hv;
    destruct (Int64_msb m) eqn:Hm;
    try discriminate Hnone;
    unfold mem_tnum in Hmem; simpl in Hmem;
    assert (Hbit: Int64.testbit (Int64.and elem (Int64.not m)) 63 = Int64.testbit v 63) by (rewrite Hmem; reflexivity);
    rewrite Int64.bits_and in Hbit by (change Int64.zwordsize with 64; lia);
    rewrite Int64.bits_not in Hbit by (change Int64.zwordsize with 64; lia);
    destruct (Int64.testbit elem 63) eqn:Helem63;
    destruct (Int64.testbit v 63) eqn:Hv63;
    destruct (Int64.testbit m 63) eqn:Hm63;
    simpl in Hbit; try discriminate Hbit;
    change 63 with (Int64.zwordsize - 1) in Helem63, Hv63, Hm63;
    try (apply testbit_sign_neg in Helem63); try (apply testbit_sign_pos in Helem63);
    try (apply testbit_sign_neg in Hv63); try (apply testbit_sign_pos in Hv63);
    try (apply testbit_sign_neg in Hm63); try (apply testbit_sign_pos in Hm63);
    unfold Int64_msb in *;
    repeat match goal with 
    | H: Int64.lt _ _ = true |- _ => rewrite Clt_Zlt_signed in H 
    | H: Int64.lt _ _ = false |- _ => rewrite Clt_Zlt_signed_false in H 
    end;
    change (Int64.signed Int64.zero) with 0 in *;
    lia.

  Ltac solve_calc_none Hcalc Hmem_a Hmem_b Hi_sign Hj_sign elem_i elem_j orig_a orig_b :=
    unfold calc_pos_pos_opt, calc_neg_neg_opt, calc_neg_pos_opt, calc_pos_neg_opt in Hcalc;
    repeat match type of Hcalc with
    | context[Int64_msb ?x] => destruct (Int64_msb x) eqn:?
    | context[Int64.ltu ?x ?y] => destruct (Int64.ltu x y) eqn:?
    | context[?x && ?y] => destruct (x && y) eqn:?
    end;
    try discriminate Hcalc;
    exfalso;
    unfold mem_tnum in Hmem_a, Hmem_b; simpl in Hmem_a, Hmem_b;
    assert (Hba: Int64.testbit (Int64.and elem_i (Int64.not (snd orig_a))) 63 = Int64.testbit (fst orig_a) 63) by (rewrite Hmem_a; reflexivity);
    assert (Hbb: Int64.testbit (Int64.and elem_j (Int64.not (snd orig_b))) 63 = Int64.testbit (fst orig_b) 63) by (rewrite Hmem_b; reflexivity);
    rewrite Int64.bits_and in Hba by (change Int64.zwordsize with 64; lia);
    rewrite Int64.bits_not in Hba by (change Int64.zwordsize with 64; lia);
    rewrite Int64.bits_and in Hbb by (change Int64.zwordsize with 64; lia);
    rewrite Int64.bits_not in Hbb by (change Int64.zwordsize with 64; lia);
    destruct (Int64.testbit elem_i 63) eqn:Hei63;
    destruct (Int64.testbit elem_j 63) eqn:Hej63;
    destruct (Int64.testbit (fst orig_a) 63) eqn:Ha_v63;
    destruct (Int64.testbit (snd orig_a) 63) eqn:Ha_m63;
    destruct (Int64.testbit (fst orig_b) 63) eqn:Hb_v63;
    destruct (Int64.testbit (snd orig_b) 63) eqn:Hb_m63;
    simpl in Hba, Hbb; try discriminate Hba; try discriminate Hbb;
    change 63 with (Int64.zwordsize - 1) in Hei63, Hej63, Ha_v63, Ha_m63, Hb_v63, Hb_m63;
    try (apply testbit_sign_neg in Hei63); try (apply testbit_sign_pos in Hei63);
    try (apply testbit_sign_neg in Hej63); try (apply testbit_sign_pos in Hej63);
    try (apply testbit_sign_neg in Ha_v63); try (apply testbit_sign_pos in Ha_v63);
    try (apply testbit_sign_neg in Ha_m63); try (apply testbit_sign_pos in Ha_m63);
    try (apply testbit_sign_neg in Hb_v63); try (apply testbit_sign_pos in Hb_v63);
    try (apply testbit_sign_neg in Hb_m63); try (apply testbit_sign_pos in Hb_m63);
    unfold Int64_msb in *;
    repeat match goal with 
    | H: Int64.lt _ _ = true |- _ => rewrite Clt_Zlt_signed in H 
    | H: Int64.lt _ _ = false |- _ => rewrite Clt_Zlt_signed_false in H 
    end;
    change (Int64.signed Int64.zero) with 0 in *;
    lia.

  Ltac drill_union :=
    simpl;
    match goal with
    | |- mem_tnum _ tnum_unknown => apply tnum_unknown_gamma
    | |- mem_tnum _ (tnum_union _ _) => apply tnum_union_sound; (left; drill_union) + (right; drill_union)
    | |- mem_tnum _ ?res => assumption
    end. 

  destruct (Coqlib.zlt (Int64.signed i) 0) as [Hi_lt | Hi_ge];
  destruct (Coqlib.zlt (Int64.signed j) 0) as [Hj_lt | Hj_ge].
  
  -
    destruct (tnum_get_negative a) as [a_neg|] eqn:Ha_neg; [| kill_none a i Hmem_a Hi_lt Ha_neg].
    destruct (tnum_get_negative b) as [b_neg|] eqn:Hb_neg; [| kill_none b j Hmem_b Hj_lt Hb_neg].
    
    destruct (calc_neg_neg_opt (Some a_neg) (Some b_neg)) as [res|] eqn:Hcalc.
    + assert (H_sound: mem_tnum (Int64.divs i j) res) by (eapply calc_neg_neg_sound; eauto).
      destruct (calc_pos_pos_opt _ _); destruct (calc_neg_pos_opt _ _); destruct (calc_pos_neg_opt _ _).
      all: drill_union.
    + solve_calc_none Hcalc Hmem_a Hmem_b Hi_lt Hj_lt i j a b.

  -
    destruct (tnum_get_negative a) as [a_neg|] eqn:Ha_neg; [| kill_none a i Hmem_a Hi_lt Ha_neg].
    destruct (tnum_get_positive b) as [b_pos|] eqn:Hb_pos; [| kill_none b j Hmem_b Hj_ge Hb_pos].
    
    destruct (calc_neg_pos_opt (Some a_neg) (Some b_pos)) as [res|] eqn:Hcalc.
    + assert (H_sound: mem_tnum (Int64.divs i j) res) by (eapply calc_neg_pos_sound; eauto).
      destruct (calc_pos_pos_opt _ _); destruct (calc_neg_neg_opt _ _); destruct (calc_pos_neg_opt _ _).
      all: drill_union.
    + solve_calc_none Hcalc Hmem_a Hmem_b Hi_lt Hj_ge i j a b.

  -
    destruct (tnum_get_positive a) as [a_pos|] eqn:Ha_pos; [| kill_none a i Hmem_a Hi_ge Ha_pos].
    destruct (tnum_get_negative b) as [b_neg|] eqn:Hb_neg; [| kill_none b j Hmem_b Hj_lt Hb_neg].
    
    destruct (calc_pos_neg_opt (Some a_pos) (Some b_neg)) as [res|] eqn:Hcalc.
    + assert (H_sound: mem_tnum (Int64.divs i j) res) by (eapply calc_pos_neg_sound; eauto).
      destruct (calc_pos_pos_opt _ _); destruct (calc_neg_neg_opt _ _); destruct (calc_neg_pos_opt _ _).
      all: drill_union.
    + solve_calc_none Hcalc Hmem_a Hmem_b Hi_ge Hj_lt i j a b.

  -
    destruct (tnum_get_positive a) as [a_pos|] eqn:Ha_pos; [| kill_none a i Hmem_a Hi_ge Ha_pos].
    destruct (tnum_get_positive b) as [b_pos|] eqn:Hb_pos; [| kill_none b j Hmem_b Hj_ge Hb_pos].
    
    destruct (calc_pos_pos_opt (Some a_pos) (Some b_pos)) as [res|] eqn:Hcalc.
    + assert (H_sound: mem_tnum (Int64.divs i j) res) by (eapply calc_pos_pos_sound; eauto).
      destruct (calc_pos_neg_opt _ _); destruct (calc_neg_neg_opt _ _); destruct (calc_neg_pos_opt _ _).
      all: drill_union.
    + solve_calc_none Hcalc Hmem_a Hmem_b Hi_ge Hj_ge i j a b.
Qed.

Lemma tnum_msb_mone : forall a, mem_tnum Int64.mone a -> Int64_msb (fst a) = true \/ Int64_msb (snd a) = true.
Proof.
  intros.
  unfold Int64_msb.
  unfold mem_tnum in *.
  rewrite <- H.
  clear.
  
  pose proof (Classical_Prop.classic (Int64.lt (snd a) Int64.zero = true)) as Heq.
  destruct Heq as [Heq | Heq].
  { auto. }

  left.
  apply not_true_is_false in Heq.
  remember (snd a) as t eqn: Ht.
  clear - Heq.

  rewrite Clt_Zlt_signed_false in Heq.
  rewrite Clt_Zlt_signed.
  change (Int64.signed Int64.zero) with 0 in *.
  rewrite testbit_sign_neg in *.
  rewrite testbit_sign_pos in *.

  rewrite Int64.bits_and.
  2:{ change (Int64.zwordsize) with 64. lia. }
  rewrite andb_true_iff.
  split.
  - 
    change (Int64.testbit Int64.mone (Int64.zwordsize - 1)) with true.
    auto.
  - rewrite Int64.bits_not.
    2:{ change (Int64.zwordsize) with 64. lia. }
    rewrite Heq.
    auto.
Qed.

Theorem tnum_sdiv_sound :
  forall a b i j
    (H_dst: gamma_val i a)
    (H_src: gamma_val j b),
  gamma_val (eval_div_s64 i j) (tnum_sdiv a b).
Proof.
  intros.
  destruct i as [ | | i | | | ]; simpl in H_dst; try contradiction.
  destruct j as [ | | j | | | ]; simpl in H_src; try contradiction.
  unfold tnum_sdiv.
  rewrite (surjective_pairing a), (surjective_pairing b).
  unfold gamma_val.
  destruct (Int64.eq (snd b) Int64.zero) eqn: Hb_m.
  {
    apply Int64.same_if_eq in Hb_m.
    apply tnum_known_eq in H_src as Hb_eq; auto.
    destruct (Int64.eq (fst b) Int64.zero) eqn: Hb_v.
    - apply Int64.same_if_eq in Hb_v.
      rewrite Hb_eq in *.
      subst j.
      rewrite Hb_v in *.
      unfold eval_div_s64; simpl.
      rewrite Int64.eq_true.
      simpl.
      destruct (Val.eq (Vlong Int64.zero) (Vlong Int64.zero)) as [Heq | Heq].
      + unfold mem_tnum.
        rewrite Int64.and_zero_l.
        simpl.
        auto.
      + exfalso.
        apply Heq; auto.
    - destruct (Int64.eq (snd a) Int64.zero) eqn: Ha_m.
      + destruct (Int64.eq (fst a) Int64_min_signed && Int64.eq (fst b) Int64.mone) eqn: Hm.
        * rewrite andb_true_iff in Hm.
          destruct Hm as (Ha_v & Hb_a).
          apply Int64.same_if_eq in Ha_v, Hb_a, Ha_m.
          unfold mem_tnum in *.
          rewrite Ha_v in *.
          rewrite Ha_m in *.
          rewrite Hb_a in *.
          rewrite Hb_m in *.
          rewrite Int64.not_zero in *.
          rewrite Int64.and_mone in *.
          subst j.
          subst i.
          unfold eval_div_s64; simpl.
          change (Int64.eq Int64.mone Int64.zero) with false.
          simpl.
          unfold Int64_min_signed.
          change (Int64.eq (Int64.repr Int64.min_signed) (Int64.repr Int64.min_signed) && Int64.eq Int64.mone Int64.mone) with true.
          simpl.
          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.zero)) as [Heq | Heq].
          {
            inversion Heq.
          }
          clear Heq.

          destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq | Heq].
          2:{ exfalso. apply Heq; auto. }
          simpl.
          clear Heq.

          unfold LLONG_MIN.
          destruct (Val.eq (Vlong (Int64.repr Int64.min_signed)) (Vlong (Int64.repr Int64.min_signed))) as [Heq | Heq].
          2:{ exfalso. apply Heq; auto. }
          simpl.
          clear Heq.
          
          rewrite Int64.not_zero.
          rewrite Int64.and_mone.
          auto.
        * apply Int64.same_if_eq in Ha_m.
          unfold mem_tnum in H_dst.
          rewrite Ha_m in H_dst.
          rewrite Int64.not_zero in *.
          rewrite Int64.and_mone in *.
          subst i.
          rewrite andb_false_iff in Hm.
          unfold eval_div_s64; simpl.
          assert (Heq: Int64.eq j Int64.zero || Int64.eq (fst a) (Int64.repr Int64.min_signed) && Int64.eq j Int64.mone = false).
          { rewrite orb_false_iff.
            unfold Int64_min_signed, mem_tnum  in *.
            rewrite Hb_m in H_src.
            rewrite Int64.not_zero in *.
            rewrite Int64.and_mone in *.
            subst j.
            rewrite Hb_v.
            split; auto.
            destruct Hm as [Hm | Hm].
            - rewrite Hm.
              auto.
            - rewrite Hm.
              lia.
          }
          rewrite Heq; clear Heq.

          subst j.
          apply mem_tnum_zero.
      + unfold eval_div_s64; simpl.
        destruct (Int64.eq j Int64.zero || Int64.eq i (Int64.repr Int64.min_signed) && Int64.eq j Int64.mone) eqn: Hm.
        * destruct (Val.eq (Vlong j) (Vlong Int64.zero)) as [Hj | Hj].
          { exfalso.
            inversion Hj.
            unfold mem_tnum in H_src.
            rewrite H0 in *.
            rewrite Int64.and_zero_l in H_src.
            rewrite Hb_eq in Hb_v.
            rewrite Int64.eq_true in Hb_v.
            lia.
          }

          rewrite orb_true_iff in Hm.
          destruct Hm as [Hm | Hm].
          { exfalso. apply Hj. f_equal. apply Int64.same_if_eq in Hm. auto. }

          rewrite andb_true_iff in *.
          destruct Hm as (Hm1 & Hm2).
          apply Int64.same_if_eq in Hm1, Hm2.
          assert (Heq: Coqlib.proj_sumbool (Val.eq (Vlong j) (Vlong Int64.mone)) && Coqlib.proj_sumbool (Val.eq (Vlong i) LLONG_MIN) = true).
          {
            rewrite andb_true_iff in *.
            rewrite Hm1, Hm2.
            destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [Heq | Heq].
            - simpl.
              split; auto.
            - exfalso. apply Heq; auto.
          }
          rewrite Heq; clear Heq.

          unfold LLONG_MIN.
          rewrite Hb_eq.
          rewrite Hb_m.
          rewrite Hm2.
          assert (H_a_neg_min: get_signed_min (match tnum_get_negative (fst a, snd a) with Some x => x | None => (Int64.zero, Int64.zero) end) = Int64.repr Int64.min_signed).
          {
            unfold tnum_get_negative, get_signed_min; simpl.
            pose proof H_dst as Hmem. unfold mem_tnum in Hmem; simpl in Hmem.
            destruct (Int64_msb (fst a)) eqn:Hmsb_v.
            - rewrite <- Hmem. apply Int64.same_bits_eq; intros n Hn.
              simpl. 
              rewrite Int64.bits_and by auto.
              destruct (Coqlib.zlt n (Int64.zwordsize - 1)).
              + unfold Int64_min_signed. 
                rewrite Hm1.
                rewrite !Int64.testbit_repr by auto.
                change Int64.min_signed with (- two_p 63).
                rewrite !Zbits.Ztestbit_neg_two_p by (change Int64.zwordsize with 64 in Hn; lia); try lia.
                destruct (Coqlib.zlt n 63); try lia. simpl; auto.
              + assert (n = Int64.zwordsize - 1) by lia; subst n.
                unfold Int64_msb in Hmsb_v.
                rewrite Clt_Zlt_signed in Hmsb_v.
                change (Int64.signed Int64.zero) with 0 in Hmsb_v.
                apply testbit_sign_neg in Hmsb_v.
                rewrite <- Hmem in Hmsb_v. rewrite Int64.bits_and in Hmsb_v by lia.
                unfold Int64_min_signed.
                change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
                rewrite Hmsb_v; auto.
            - rewrite Hm1 in H_dst.
              apply tnum_msb in H_dst as Hmsb_or. destruct Hmsb_or as [Hmsb_v' | Hmsb_m].
              { rewrite Hmsb_v in Hmsb_v'; discriminate. }
              rewrite Hmsb_m.
              rewrite <- Hmem. apply Int64.same_bits_eq; intros n Hn.
              simpl. 
              rewrite Int64.bits_or by auto. rewrite Int64.bits_and by auto.
              destruct (Coqlib.zlt n (Int64.zwordsize - 1)).
              + unfold Int64_min_signed. 
                rewrite Hm1. 
                rewrite !Int64.testbit_repr by auto. 
                change Int64.min_signed with (- two_p 63). 
                rewrite !Zbits.Ztestbit_neg_two_p by (change Int64.zwordsize with 64 in Hn; lia); try lia.
                destruct (Coqlib.zlt n 63); try lia.
              + assert (n = Int64.zwordsize - 1) by lia; subst n.
                unfold Int64_min_signed.
                change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
                rewrite orb_true_r; auto.
          }
          unfold tnum_sdiv_common.
          change (tnum_get_positive (Int64.mone, Int64.zero)) with (@None tnum).
          change (tnum_get_negative (Int64.mone, Int64.zero)) with (Some (Int64.mone, Int64.zero)).
          
          destruct (tnum_get_negative (fst a, snd a)) as [a_neg|] eqn:Ha_neg.
          2:{
            unfold get_signed_min in H_a_neg_min. simpl in H_a_neg_min.
            apply (f_equal Int64.signed) in H_a_neg_min.
            change (Int64.signed Int64.zero) with 0 in H_a_neg_min.
            change (Int64.signed (Int64.repr Int64.min_signed)) with (-9223372036854775808) in H_a_neg_min.
            lia.
          }
          unfold calc_neg_neg_opt.
        
          assert (H_calc : Int64.eq (get_signed_min a_neg) Int64_min_signed && Int64.eq (get_signed_max (Int64.mone, Int64.zero)) Int64.mone = true).
          { rewrite H_a_neg_min. reflexivity. }
          rewrite H_calc.
          simpl.

          Opaque tnum_union.
          destruct (Int64_msb (fst a)); destruct (Int64_msb (snd a)); simpl.
          all: repeat match goal with 
                 | |- context [if ?cond then _ else _] => destruct cond; simpl
               end.
          Transparent tnum_union.
          all: repeat apply tnum_union_sound.
          all: repeat ( (left; apply tnum_unknown_gamma) || right ).
          all: try apply tnum_unknown_gamma.

        * rewrite orb_false_iff in Hm.
          destruct Hm as (Hm1 & Hm2).
          apply tnum_sdiv_common_sound; auto.
          --
             intro Hj_eq; subst j.
             rewrite Hj_eq in Hm1.
             rewrite Int64.eq_true in Hm1; discriminate.
          --
             intro H_over; destruct H_over as [Hi Hj].
             rewrite Hi, Hj in Hm2.
             rewrite !Int64.eq_true in Hm2.
             simpl in Hm2; discriminate.
  }
  -
    destruct (Int64.eq (fst b) Int64.zero) eqn:Hb_v0.
          +
            unfold eval_div_s64, LLONG_MIN; simpl.
            destruct (Val.eq (Vlong j) (Vlong Int64.zero)) as [Hj0 | Hj0].
            {
              inversion Hj0; subst j.
              rewrite Int64.eq_true. simpl. apply tnum_unknown_gamma. }
              
            destruct (Val.eq (Vlong j) (Vlong Int64.mone)) as [Hj1 | Hj1]; simpl.
            { destruct (Val.eq (Vlong i) (Vlong (Int64.repr Int64.min_signed))) as [Hi_min | Hi_min]; simpl.
              -
                inversion Hj1; subst j. inversion Hi_min; subst i.
                rewrite !Int64.eq_true. simpl. apply tnum_unknown_gamma.
              -
                inversion Hj1; subst j.
                destruct (Int64.eq i (Int64.repr Int64.min_signed)) eqn:E_i.
                { apply Int64.same_if_eq in E_i. exfalso. apply Hi_min. f_equal. auto. }
                simpl. apply tnum_unknown_gamma.
            }
            {
              destruct (Int64.eq j Int64.zero) eqn:E_j0.
              { apply Int64.same_if_eq in E_j0. exfalso. apply Hj0. f_equal. auto. }
              destruct (Int64.eq j Int64.mone) eqn:E_j1.
              { apply Int64.same_if_eq in E_j1. exfalso. apply Hj1. f_equal. auto. }
              destruct (Int64.eq i (Int64.repr Int64.min_signed)).
              all: simpl; apply tnum_unknown_gamma.
            }
    + simpl.
      unfold eval_div_s64; simpl.
      destruct (Int64.eq j Int64.zero || Int64.eq i (Int64.repr Int64.min_signed) && Int64.eq j Int64.mone) eqn: Hm.
      *
                destruct (Val.eq (Vlong j) (Vlong Int64.zero)) as [Hj | Hj].
                {
                  exfalso. inversion Hj. subst j.
                  unfold mem_tnum in H_src. rewrite Int64.and_zero_l in H_src.
                  rewrite <- H_src in Hb_v0. rewrite Int64.eq_true in Hb_v0. discriminate.
                }
                
                rewrite orb_true_iff in Hm.
                destruct Hm as [Hm_zero | Hm_over].
                { exfalso. apply Hj. f_equal. apply Int64.same_if_eq in Hm_zero. auto. }
                rewrite andb_true_iff in Hm_over. destruct Hm_over as (Hm1 & Hm2).
                apply Int64.same_if_eq in Hm1, Hm2.
                
                unfold tnum_sdiv_common.
                destruct (tnum_get_negative (fst a, snd a)) as [a_neg|] eqn:Ha_neg.
                2:{
                  rewrite Hm1 in H_dst. apply tnum_msb in H_dst.
                  unfold tnum_get_negative in Ha_neg. destruct a as [a_v a_m]; simpl in *.
                  destruct H_dst as [H_v | H_m].
                  - rewrite H_v in Ha_neg; discriminate.
                  - destruct (Int64_msb a_v); [discriminate | rewrite H_m in Ha_neg; discriminate].
                }
                
                destruct (tnum_get_negative (fst b, snd b)) as [b_neg|] eqn:Hb_neg.
                2:{
                  rewrite Hm2 in H_src. apply tnum_msb_mone in H_src.
                  unfold tnum_get_negative in Hb_neg. destruct b as [b_v b_m]; simpl in *.
                  destruct H_src as [H_v | H_m].
                  - rewrite H_v in Hb_neg; discriminate.
                  - destruct (Int64_msb b_v); [discriminate | rewrite H_m in Hb_neg; discriminate].
                }

                assert (H_a_neg_min: get_signed_min a_neg = Int64.repr Int64.min_signed).
                {
                  unfold tnum_get_negative in Ha_neg. unfold get_signed_min.
                  destruct a as [a_v a_m]. simpl in *.
                  pose proof H_dst as Hmem. unfold mem_tnum in Hmem. simpl in Hmem.
                  destruct (Int64_msb a_v) eqn:Hmsb_v.
                  - injection Ha_neg as <-. simpl.
                    rewrite <- Hmem. apply Int64.same_bits_eq; intros n Hn.
                    simpl. rewrite Int64.bits_and by auto.
                    destruct (Coqlib.zlt n (Int64.zwordsize - 1)).
                    + unfold Int64_min_signed. rewrite Hm1. rewrite !Int64.testbit_repr by auto.
                      change Int64.min_signed with (- two_p 63).
                      rewrite !Zbits.Ztestbit_neg_two_p by (change Int64.zwordsize with 64 in Hn; lia); try lia.
                      destruct (Coqlib.zlt n 63); try lia. simpl; auto.
                    + assert (n = Int64.zwordsize - 1) by lia; subst n.
                      unfold Int64_msb in Hmsb_v. rewrite Clt_Zlt_signed in Hmsb_v.
                      change (Int64.signed Int64.zero) with 0 in Hmsb_v.
                      apply testbit_sign_neg in Hmsb_v.
                      rewrite <- Hmem in Hmsb_v. rewrite Int64.bits_and in Hmsb_v by lia.
                      unfold Int64_min_signed. change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
                      rewrite Hmsb_v; auto.
                  - rewrite Hm1 in H_dst. apply tnum_msb in H_dst as Hmsb_or.
                    destruct Hmsb_or as [Hmsb_v' | Hmsb_m_true].
                    { simpl in Hmsb_v'. rewrite Hmsb_v in Hmsb_v'; discriminate. }
                    simpl in Hmsb_m_true. rewrite Hmsb_m_true in Ha_neg. injection Ha_neg as <-.
                    rewrite <- Hmem. apply Int64.same_bits_eq; intros n Hn.
                    simpl. rewrite Int64.bits_or by auto. rewrite Int64.bits_and by auto.
                    destruct (Coqlib.zlt n (Int64.zwordsize - 1)).
                    + unfold Int64_min_signed. rewrite Hm1. rewrite !Int64.testbit_repr by auto.
                      change Int64.min_signed with (- two_p 63).
                      rewrite !Zbits.Ztestbit_neg_two_p by (change Int64.zwordsize with 64 in Hn; lia); try lia.
                      destruct (Coqlib.zlt n 63); try lia.
                    + assert (n = Int64.zwordsize - 1) by lia; subst n.
                      unfold Int64_min_signed. change (Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1)) with true.
                      rewrite orb_true_r; auto.
                }

                assert (H_b_neg_max: get_signed_max b_neg = Int64.mone).
                {
                  assert (Hmem_b_neg: mem_tnum Int64.mone b_neg).
                  { rewrite Hm2 in H_src. 
                    apply tnum_get_negative_sound with (a := b) (i := Int64.mone) (a_neg := b_neg).
                    - exact H_src.
                    - change (Int64.signed Int64.mone) with (-1). lia.
                    - destruct b. exact Hb_neg.
                  }
                  unfold mem_tnum in Hmem_b_neg. rewrite Int64.and_mone_l in Hmem_b_neg.
                  unfold get_signed_max. rewrite <- Hmem_b_neg.
                  apply Int64.same_bits_eq; intros n Hn.
                  rewrite Int64.bits_or by auto. rewrite Int64.bits_not by auto.
                  destruct b_neg as [b_neg_v b_neg_m]. simpl in *.
                  rewrite Int64.bits_mone by auto.
                  destruct (Int64.testbit b_neg_m n); reflexivity.
                }

                subst i j. unfold LLONG_MIN.
                assert (H_if : Coqlib.proj_sumbool (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) && Coqlib.proj_sumbool (Val.eq (Vlong (Int64.repr Int64.min_signed)) (Vlong (Int64.repr Int64.min_signed))) = true).
                {
                  unfold Coqlib.proj_sumbool.
                  destruct (Val.eq (Vlong Int64.mone) (Vlong Int64.mone)) as [_ | Hneq1]; [|exfalso; apply Hneq1; auto].
                  destruct (Val.eq (Vlong (Int64.repr Int64.min_signed)) (Vlong (Int64.repr Int64.min_signed))) as [_ | Hneq2]; [|exfalso; apply Hneq2; auto].
                  reflexivity.
                }
                rewrite H_if. simpl.
                unfold tnum_union_opt. unfold calc_neg_neg_opt.
                assert (H_calc : Int64.eq (get_signed_min a_neg) Int64_min_signed && Int64.eq (get_signed_max b_neg) Int64.mone = true).
                { rewrite H_a_neg_min, H_b_neg_max. reflexivity. }
                rewrite H_calc.
                
                Opaque tnum_union.
                repeat match goal with
                | |- context [if ?cond then _ else _] => destruct cond; simpl
                end.
                Transparent tnum_union.
                
               Ltac find_unknown :=
            match goal with
            | |- mem_tnum _ tnum_unknown => apply tnum_unknown_gamma
            | |- _ \/ _ => (left; find_unknown) + (right; find_unknown)
            | |- mem_tnum _ (tnum_union _ _) => apply tnum_union_sound; find_unknown
            end.
          
          all: find_unknown.

      *
            rewrite orb_false_iff in Hm.
            destruct Hm as (Hm1 & Hm2).
            apply tnum_sdiv_common_sound; auto.
            -- intro Hj_eq; subst j.
               rewrite Int64.eq_true in Hm1; discriminate.
            -- intro H_over; destruct H_over as [Hi Hj].
               rewrite Hi, Hj in Hm2.
               rewrite !Int64.eq_true in Hm2.
               simpl in Hm2; discriminate.
Qed.

(** On well-formed tnums, the common known bits agree exactly when the
    sets of represented values have a common member. *)
Theorem tnum_overlap_correct : forall a b,
  wf_tnum a -> wf_tnum b ->
  tnum_overlap a b = true <-> exists x, mem_tnum x a /\ mem_tnum x b.
Proof.
  intros a b Ha Hb. unfold tnum_overlap.
  split.
  - intros H. apply Int64.same_if_eq in H.
    exists (Int64.or (fst a) (fst b)).
    split; unfold mem_tnum; apply Int64.same_bits_eq; intros i Hi;
      pose proof (f_equal (fun x => Int64.testbit x i) H) as Hagree;
      pose proof (f_equal (fun x => Int64.testbit x i) Ha) as Hwa;
      pose proof (f_equal (fun x => Int64.testbit x i) Hb) as Hwb;
      cbn beta in Hagree, Hwa, Hwb;
      rewrite !Int64.bits_and, !Int64.bits_not in Hagree by lia;
      rewrite Int64.bits_and, Int64.bits_zero in Hwa, Hwb by lia;
      rewrite Int64.bits_and, Int64.bits_or, Int64.bits_not by lia;
      destruct (Int64.testbit (fst a) i), (Int64.testbit (snd a) i),
               (Int64.testbit (fst b) i), (Int64.testbit (snd b) i);
      simpl in *; congruence.
  - intros (x & Hxa & Hxb).
    assert (H : Int64.and (fst a) (Int64.and (Int64.not (snd a)) (Int64.not (snd b))) =
                Int64.and (fst b) (Int64.and (Int64.not (snd a)) (Int64.not (snd b)))).
    { apply Int64.same_bits_eq. intros i Hi.
      pose proof (mem_tnum_bit x a i Hxa Hi) as Hba.
      pose proof (mem_tnum_bit x b i Hxb Hi) as Hbb.
      rewrite !Int64.bits_and, !Int64.bits_not by lia.
      rewrite <- Hba, <- Hbb.
      btauto. }
    rewrite H. apply Int64.eq_true.
Qed.

(** Alignment is exact: every member has the reported low zero bits,
    and if the count is below 64, a member sets the next bit. *)
Theorem tnum_alignment_correct : forall a,
  wf_tnum a ->
  let k := Int.unsigned (tnum_alignment a) in
  0 <= k <= Int64.zwordsize /\
  (forall x i, mem_tnum x a -> 0 <= i < k -> Int64.testbit x i = false) /\
  (k < Int64.zwordsize -> exists x, mem_tnum x a /\ Int64.testbit x k = true).
Proof.
  intros [v m] Hwf. cbn zeta. unfold tnum_alignment. cbn [fst snd].
  set (max := Int64.or v m).
  set (u := Int64.unsigned max).
  assert (Hmember : mem_tnum max (v,m)).
  { subst max. rewrite <- (Int64.and_idem m) at 1.
    apply tnum_member_from_submask. exact Hwf. }
  assert (Hlower : forall x i, mem_tnum x (v,m) -> 0 <= i < Int64.zwordsize ->
    Int64.testbit max i = false -> Int64.testbit x i = false).
  { intros x i Hx Hi Hzero.
    subst max. rewrite Int64.bits_or in Hzero by lia.
    apply orb_false_iff in Hzero as [Hv Hm].
    pose proof (mem_tnum_bit x (v,m) i Hx Hi) as Hbit.
    cbn [fst snd] in Hbit. rewrite Hv, Hm in Hbit.
    now rewrite andb_true_r in Hbit. }
  destruct (Z.eqb u 0) eqn:Hu.
  - apply Z.eqb_eq in Hu. change (Int.unsigned (Int.repr 64)) with 64.
    change Int64.zwordsize with 64. repeat split; try lia.
    intros x i Hx Hi. apply Hlower; try assumption.
    change (Z.testbit u i = false). rewrite Hu, Z.testbit_0_l. reflexivity.
  - apply Z.eqb_neq in Hu.
    pose proof (Int64.unsigned_range max) as Hrange.
    change (0 <= u < 2 ^ 64) in Hrange.
    assert (Hpos : 0 < u) by lia.
    destruct (Z_lsb_is_pow2 u Hpos) as (_ & k & Hk & Hlsb).
    pose proof (Z_lsb_range u 64 ltac:(lia)) as Hlsb_range.
    assert (Hk64 : k < 64).
    { destruct (Z_lt_ge_dec k 64); [assumption |].
      assert (2 ^ 64 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia).
      lia. }
    rewrite <- Hlsb, Z.log2_pow2 by lia.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    split; [change Int64.zwordsize with 64; lia |]. split.
    + intros x i Hx Hi. apply Hlower; try assumption.
      * change Int64.zwordsize with 64. lia.
      * change (Z.testbit u i = false).
        apply Z_testbit_lt_lsb; [lia |].
        rewrite <- Hlsb.
        replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
        apply Z.ones_spec_low. lia.
    + intros _. exists max. split; [exact Hmember |].
      change (Z.testbit u k = true).
      assert (Hbit : Z.testbit (Z.land u (-u)) k = true).
      { rewrite <- Hlsb. now apply Z.pow2_bits_true. }
      rewrite Z.land_spec in Hbit. now apply andb_true_iff in Hbit as [].
Qed.

(** Specification of the pure buffer interface used by the formatters. *)
Definition tnum_format_result (size: N) (text: String.string)
    (result: String.string * nat) : Prop :=
  snd result = String.length text /\
  match size with
  | N0 => fst result = String.EmptyString
  | Npos _ =>
      exists prefix suffix,
        String.append prefix suffix = text /\
        String.length prefix =
          Nat.min (Nat.pred (N.to_nat size)) (String.length text) /\
        fst result = String.append prefix (String.String Ascii.zero String.EmptyString)
  end.

Local Lemma tnum_string_prefix : forall count text,
  (count <= String.length text)%nat ->
  exists suffix,
    String.append (String.substring 0 count text) suffix = text /\
    String.length (String.substring 0 count text) = count.
Proof.
  induction count as [|count IH]; intros text Hlen.
  - exists text. destruct text; split; reflexivity.
  - destruct text as [|c text]; simpl in Hlen; [lia |].
    destruct (IH text ltac:(lia)) as (suffix & Htext & Hcount).
    exists suffix. simpl. rewrite Htext, Hcount. auto.
Qed.

Local Lemma tnum_format_buffer_correct : forall size text,
  tnum_format_result size text (tnum_format_buffer size text).
Proof.
  intros [|size] text; unfold tnum_format_result, tnum_format_buffer;
    cbn [fst snd]; split; [reflexivity | reflexivity | reflexivity |].
  set (count := N.to_nat (N.min (N.pred (Npos size)) (N.of_nat (String.length text)))).
  assert (Hcount : count = Nat.min (Nat.pred (N.to_nat (Npos size))) (String.length text)).
  { subst count. now rewrite N2Nat.inj_min, N2Nat.inj_pred, Nat2N.id. }
  destruct (tnum_string_prefix count text ltac:(rewrite Hcount; apply Nat.le_min_r))
    as (suffix & Htext & Hlen).
  exists (String.substring 0 count text), suffix. rewrite Hlen. auto.
Qed.

Import Ascii.

Theorem tnum_sbin_bits_correct : forall a width,
  String.length (tnum_sbin_bits a width) = width /\
  (forall i, (i < width)%nat ->
    let bit := Z.of_nat (width - S i) in
    String.get i (tnum_sbin_bits a width) =
      Some (if Int64.testbit (snd a) bit then "x"%char
            else if Int64.testbit (fst a) bit then "1"%char else "0"%char)).
Proof.
  intros a width; induction width as [|width [Hlen Hget]].
  - split; [reflexivity | lia].
  - split.
    + simpl. now rewrite Hlen.
    + intros [|i] Hi.
      * replace (S width - S 0)%nat with width by lia. reflexivity.
      * replace (S width - S (S i))%nat with (width - S i)%nat by lia.
        apply Hget. lia.
Qed.

Theorem tnum_sbin_correct : forall size a,
  tnum_format_result size (tnum_sbin_bits a 64) (tnum_sbin size a) /\
  snd (tnum_sbin size a) = 64%nat.
Proof.
  intros size a.
  pose proof (tnum_format_buffer_correct size (tnum_sbin_bits a 64)) as Hformat.
  split; [exact Hformat |].
  destruct Hformat as [Hlen _]. unfold tnum_sbin. rewrite Hlen.
  apply tnum_sbin_bits_correct.
Qed.

Theorem tnum_strn_buffer_correct : forall size a,
  if N.leb size (Z.to_N Int.max_signed) then
    tnum_format_result size (tnum_strn_text a) (tnum_strn size a)
  else tnum_strn size a = (String.EmptyString, O).
Proof.
  intros size a. unfold tnum_strn.
  destruct (N.leb size (Z.to_N Int.max_signed)).
  - apply tnum_format_buffer_correct.
  - reflexivity.
Qed.
