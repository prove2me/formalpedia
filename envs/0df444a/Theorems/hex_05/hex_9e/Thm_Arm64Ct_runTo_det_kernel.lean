-- Prove2me | Theorems.hex_05.hex_9e.Thm_Arm64Ct_runTo_det_kernel
-- name    : Arm64Ct.runTo_det_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.076832+00:00
-- url     : https://prove2.me/theorems/059eaf59-cd14-57f1-b51a-0e18820caa34
-- title:
--   Runs to a stop under a deterministic kernel are unique
-- statement:
--   For every kernel `k`, if `RunTo (kernelProgram k) stop s t a` and `RunTo (kernelProgram k) stop s u b`, then `t = u` and `a = b`: the run to the first state satisfying `stop`, and its effect trace, are determined by `s`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.runTo_det_kernel (k : State → State) {stop : State → Prop} {s t u : State}
    {a b : List Effect} (h1 : RunTo (kernelProgram k) stop s t a)
    (h2 : RunTo (kernelProgram k) stop s u b) : t = u ∧ a = b := by
  sorry
