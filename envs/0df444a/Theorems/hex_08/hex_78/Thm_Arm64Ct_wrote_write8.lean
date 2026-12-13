-- Prove2me | Theorems.hex_08.hex_78.Thm_Arm64Ct_wrote_write8
-- name    : Arm64Ct.wrote_write8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.124198+00:00
-- url     : https://prove2.me/theorems/0878b4cc-3421-5293-ac23-93e0681b1dcf
-- title:
--   A byte write inside the footprint
-- statement:
--   If `Wrote A m m'`, the byte `a` is readable-writable in `m'` (`IsRw m' a`) and lies in `A`, then `Wrote A m (m'.write8 a v)`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_write8 {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') (a : BitVec 64)
    (v : BitVec 8) (hrw : IsRw m' a) (hA : A a) : Wrote A m (m'.write8 a v) := by
  sorry
