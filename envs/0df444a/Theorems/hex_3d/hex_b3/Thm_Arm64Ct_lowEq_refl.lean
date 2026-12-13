-- Prove2me | Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
-- name    : Arm64Ct.lowEq_refl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.938171+00:00
-- url     : https://prove2.me/theorems/3db3d810-2321-5d00-af89-4abfac17ca94
-- title:
--   Low equivalence is reflexive
-- statement:
--   For every set of secret places `S` and state `s`, `LowEq S s s`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  sorry
