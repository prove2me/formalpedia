-- Prove2me | Theorems.hex_1b.hex_70.Thm_Arm64Ct_lowEq_symm
-- name    : Arm64Ct.lowEq_symm
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.378707+00:00
-- url     : https://prove2.me/theorems/1b70906c-8284-5d83-aaf6-bc7a6a6bd067
-- title:
--   Low equivalence is symmetric
-- statement:
--   If `LowEq S s₁ s₂`, then `LowEq S s₂ s₁`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.lowEq_symm {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) : LowEq S s₂ s₁ := by
  sorry
