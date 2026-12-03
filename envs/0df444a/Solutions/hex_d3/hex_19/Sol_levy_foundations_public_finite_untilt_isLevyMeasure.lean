-- Prove2me | solution 1 for levy_foundations_public_finite_untilt_isLevyMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:28.680077+00:00
-- url     : https://prove2.me/submissions/252e8806-00e6-4ccb-a6f8-d535e9d57033

import Mathlib.MeasureTheory.Measure.WithDensity
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (η : Measure ℝ) [IsFiniteMeasure η] :
    IsLevyMeasure
      (η.withDensity (fun x : ℝ =>
        ENNReal.ofReal ((min (1 : ℝ) (x ^ 2))⁻¹))) := by
  constructor
  · rw [withDensity_apply _ (measurableSet_singleton 0)]
    simp
  · have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((min (1 : ℝ) (x ^ 2))⁻¹)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.min (measurable_id.pow_const 2)).inv)
    calc
      (∫⁻ x, ENNReal.ofReal (min (1 : ℝ) (x ^ 2))
          ∂(η.withDensity (fun x : ℝ => ENNReal.ofReal ((min (1 : ℝ) (x ^ 2))⁻¹))))
          ≤ ∫⁻ x, ENNReal.ofReal ((min (1 : ℝ) (x ^ 2))⁻¹) *
              ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂η :=
        lintegral_withDensity_le_lintegral_mul η hm _
      _ ≤ ∫⁻ _ : ℝ, 1 ∂η := by
        apply lintegral_mono
        intro x
        dsimp only
        have hw : 0 ≤ min (1 : ℝ) (x ^ 2) := le_min zero_le_one (sq_nonneg x)
        by_cases h : min (1 : ℝ) (x ^ 2) = 0
        · simp [h]
        · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw), inv_mul_cancel₀ h]
          simp
      _ < ⊤ := by simpa only [lintegral_one] using (measure_lt_top η Set.univ)
