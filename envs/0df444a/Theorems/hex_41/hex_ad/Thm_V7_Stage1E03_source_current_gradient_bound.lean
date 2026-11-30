-- Prove2me | Theorems.hex_41.hex_ad.Thm_V7_Stage1E03_source_current_gradient_bound
-- name    : V7.Stage1E03.source_current_gradient_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:28:21.977984+00:00
-- url     : https://prove2.me/theorems/41ad41e4-1d8b-42ad-8c03-f5fba42b48d7
-- title:
--   Stage1 E03: source current gradient bound
-- statement:
--   The scalar consequence needed by the radius branch, derived from the
--   current frozen E01/E02 carriers rather than from the legacy Stage-10
--   composition theorem.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/AnalyticBridge.lean#L127-L193
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/AnalyticBridge.lean#L127-L193

import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.source_current_gradient_bound (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hD : 0 < D) (hn : 1 ≤ n)
    (hDR : inst.R ≤ D) (report : TrialReport d)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check)
    (hguards : report.checkedGuards = sourceGuardSchedule inst M n) :
    lpNorm 2 (inst.oracle.gradient
        ((sourcePhaseBData inst M n (sourceU inst M n)).u n)) ≤
      2 * Real.sqrt 2 * M * D / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by sorry
