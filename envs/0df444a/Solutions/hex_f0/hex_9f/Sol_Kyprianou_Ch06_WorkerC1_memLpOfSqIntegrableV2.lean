-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.memLpOfSqIntegrableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:08:59.418176+00:00
-- url     : https://prove2.me/submissions/483b321b-fd44-4bc7-820c-5765f4b5a7e5

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {α : Type} [MeasurableSpace α] (μ : Measure α)
    (h : α → ℝ) (hh : ∀ a, 0 ≤ h a)
    (h2 : Integrable (fun a => (h a) ^ 2) μ) :
    MemLp h (ENNReal.ofReal 2) μ := by
  have hcmp := Real.continuous_sqrt.comp_aestronglyMeasurable h2.aestronglyMeasurable
  refine ⟨hcmp.congr (Filter.Eventually.of_forall (fun a => Real.sqrt_sq (hh a))), ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)]
  have hto : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  rw [hto]
  have hpt : ∀ a, (‖h a‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal ((h a) ^ 2) := by
    intro a
    rw [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have heq : (fun a => (‖h a‖ₑ) ^ (2 : ℝ)) = fun a => ENNReal.ofReal ((h a) ^ 2) :=
    funext hpt
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal h2
    (Filter.Eventually.of_forall (fun a => sq_nonneg (h a)))]
  exact ENNReal.ofReal_lt_top
