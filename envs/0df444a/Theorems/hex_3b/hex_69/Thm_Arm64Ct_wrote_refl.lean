-- Prove2me | Theorems.hex_3b.hex_69.Thm_Arm64Ct_wrote_refl
-- name    : Arm64Ct.wrote_refl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.041506+00:00
-- url     : https://prove2.me/theorems/3b6976bf-fc0a-5077-af25-ed1ae85d558d
-- title:
--   A memory is written from itself on any footprint
-- statement:
--   `Wrote A m m` for every `A` and `m`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m := by
  sorry
