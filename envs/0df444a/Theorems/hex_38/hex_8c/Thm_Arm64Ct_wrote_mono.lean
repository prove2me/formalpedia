-- Prove2me | Theorems.hex_38.hex_8c.Thm_Arm64Ct_wrote_mono
-- name    : Arm64Ct.wrote_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.419947+00:00
-- url     : https://prove2.me/theorems/388c7528-8605-5984-b5f9-cc527926a902
-- title:
--   A footprint can be enlarged
-- statement:
--   If `Wrote A m m'` and `A` is contained in `B`, then `Wrote B m m'`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (hab : ∀ x, A x → B x) : Wrote B m m' := by
  sorry
