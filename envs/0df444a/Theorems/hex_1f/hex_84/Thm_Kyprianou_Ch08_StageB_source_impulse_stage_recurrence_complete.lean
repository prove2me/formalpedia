-- Prove2me | Theorems.hex_1f.hex_84.Thm_Kyprianou_Ch08_StageB_source_impulse_stage_recurrence_complete
-- name    : Kyprianou.Ch08.StageB.source_impulse_stage_recurrence_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:30.112883+00:00
-- url     : https://prove2.me/theorems/1f8412c3-4973-56ca-a553-6703250dc700
-- title:
--   Stage reward recurrence for the actual spectrally negative source
-- statement:
--   The initial stage expectation is the first strict lower payoff times the initial-state factor. The next stage expectation is the product of the first successful upper discount expectation and the fresh stage reward expectation, on the completed natural filtration.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch08_StageB_levy_stopped_reward_factor_on_path_trace
import Theorems.hex_77.hex_1e.Thm_Kyprianou_Ch08_StageB_sup_impulse_stage_reward_measurable
import Theorems.hex_bf.hex_b7.Thm_Kyprianou_Ch08_StageB_impulse_stage_cycle_law_avram
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.source_impulse_stage_recurrence_complete (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (q θ x a d : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d) :
    let E := ENNReal.ofReal (Real.exp (-θ*a))
    let p := ∫⁻ w, ENNReal.ofReal (strictUpperCycleDiscount D.X q (a-x) (a+d) w) ∂P
    let L := ∫⁻ w, ENNReal.ofReal (strictDownTiltedCyclePayoff D.X q θ (a-x) (a+d) w) ∂P
    (∫⁻ w, impulseStageReward D.X q θ x a d 0 w ∂P) = E * L ∧
    ∀ n : ℕ, (∫⁻ w, impulseStageReward D.X q θ x a d (n+1) w ∂P) =
      p * ∫⁻ w, impulseStageReward D.X q θ 0 a d n w ∂P := by sorry
