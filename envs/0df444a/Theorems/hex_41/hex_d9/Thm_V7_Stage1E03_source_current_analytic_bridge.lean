-- Prove2me | Theorems.hex_41.hex_d9.Thm_V7_Stage1E03_source_current_analytic_bridge
-- name    : V7.Stage1E03.source_current_analytic_bridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:27:37.954795+00:00
-- url     : https://prove2.me/theorems/41d92649-5f81-4ddf-a38c-b1be2d4a0bbd
-- title:
--   Stage1 E03: source current analytic bridge
-- statement:
--   The Stage1 E03 construction uses the source current analytic bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/AnalyticBridge.lean#L37-L122
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/AnalyticBridge.lean#L37-L122

import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.source_current_analytic_bridge (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hn : 1 ≤ n)
    (hDR : inst.R ≤ D) (report : TrialReport d)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check)
    (hguards : report.checkedGuards = sourceGuardSchedule inst M n) :
    let phaseA := sourcePhaseAData inst M D n
    let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
    (phaseA.inst.oracle.value (phaseA.x n) - phaseA.inst.fstar ≤
        phaseA.M * phaseA.D ^ (2 : ℕ) / (2 * phaseA.A n) ∧
      phaseA.M * phaseA.D ^ (2 : ℕ) / (2 * phaseA.A n) ≤
        2 * phaseA.M * phaseA.D ^ (2 : ℕ) / ((n : ℝ) + 1) ^ (2 : ℕ)) ∧
    ((lpNorm 2 (phaseB.oracle.gradient (phaseB.u n))) ^ (2 : ℕ) ≤
        2 * phaseB.M * (phaseB.oracle.value phaseB.U - phaseB.fstar) /
          (phaseB.theta 0) ^ (2 : ℕ) ∧
      phaseB.theta 0 ≥ ((n : ℝ) + 1) / Real.sqrt 2) := by sorry
