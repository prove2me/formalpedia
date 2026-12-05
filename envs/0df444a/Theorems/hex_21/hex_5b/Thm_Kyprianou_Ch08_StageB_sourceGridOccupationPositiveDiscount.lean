-- Prove2me | Theorems.hex_21.hex_5b.Thm_Kyprianou_Ch08_StageB_sourceGridOccupationPositiveDiscount
-- name    : Kyprianou.Ch08.StageB.sourceGridOccupationPositiveDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:07:24.993112+00:00
-- url     : https://prove2.me/theorems/215bceb3-e038-5a95-86b0-3d6dedb3ff12
-- title:
--   Actual killed occupation CDF for a positively discounted impulse grid
-- statement:
--   The killed upper-reserve occupation of the fixed delayed grid equals a geometric-cycle scale primitive. The real CDF value is also nonnegative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch08_StageB_sourceGridOccupationResetRecurrence
import Theorems.hex_f5.hex_fb.Thm_Kyprianou_Ch08_StageB_sourceGridAndIntervalOccupationBothOrders
import Theorems.hex_1b.hex_ef.Thm_Kyprianou_Ch08_StageB_positiveGridOccupationFinite
import Theorems.hex_df.hex_81.Thm_Kyprianou_Ch08_StageB_finiteImpulseCDFRecurrenceWithSign
import Theorems.hex_f1.hex_b6.Thm_Kyprianou_Ch08_StageB_killedIntervalUpperOccupationWithSign
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Classical

/-- The exact killed occupation CDF of the fixed impulse reserve grid, for
strictly positive discount; the ordinary killed intervals recur at reserve a. -/

theorem Kyprianou.Ch08.StageB.sourceGridOccupationPositiveDiscount (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q x a d y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hd : 0 < d) (hy : 0 ≤ y) (hya : y ≤ a) (hstep : W q a < W q (a+d)) :
    let J := fun z : ℝ => ∫ t in (0 : ℝ)..z, W q t
    let C := W q (a-x) * ((J (y+d)-J y)/(W q (a+d)-W q a))-J (max (y-x) 0)
    0 ≤ C ∧ (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
      P {w | (t : WithTop ℝ≥0) < supImpulseRuin D.X x a d w ∧ a-y ≤ supImpulseReserve D.X x a d t w}
      ∂positiveTimeLebesgue) =
    ENNReal.ofReal C := by sorry
