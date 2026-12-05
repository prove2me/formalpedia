-- Prove2me | Theorems.hex_10.hex_18.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor_complete
-- name    : Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:55.537475+00:00
-- url     : https://prove2.me/theorems/1018697a-4095-56c6-a0d7-5226b9762ee6
-- title:
--   Nonnegative future path rewards factor at successful strict upper passage
-- statement:
--   On a complete probability space carrying the chapter’s spectrally negative source, the first upper exit discount, killed at a competing strict lower exit, factors against any nonnegative measurable functional of the restarted increments. Measurability is only required on the trace of right-continuous and locally upper bounded paths.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch08_StageB_levy_stopped_reward_factor_on_path_trace
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor_complete (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (q r₀ b : ℝ)
    (R : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hR : Measurable (fun f :
      {g : ℝ≥0 → ℝ | (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = g s}} => R f.val)) :
    let U := tauPlus (shifted D.X r₀) b
    let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q r₀ b w)
    let u := fun w => (U w).untopD (0 : ℝ≥0)
    (∫⁻ w, H w * R (fun t => D.X (u w+t) w - D.X (u w) w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (fun t => D.X t w) ∂P := by sorry
