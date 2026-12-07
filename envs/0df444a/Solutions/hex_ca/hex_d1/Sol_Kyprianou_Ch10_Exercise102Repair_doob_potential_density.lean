-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.doob_potential_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:18:08.591483+00:00
-- url     : https://prove2.me/submissions/0799d188-4157-4081-898e-4de28bb804a0

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Multiplication of the unconditioned occupation density by the harmonic function
gives the density of the positive-conditioned occupation measure. -/
theorem solution (x : ℝ) (hx : 0 < x)
    (d : ℝ → ℝ) (hd : Measurable d) (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ y, B.indicator (fun y => ENNReal.ofReal (y / x)) y
      ∂((volume.restrict (Ici (0 : ℝ))).withDensity (fun y => ENNReal.ofReal (d y)))) =
    ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / x) * d y) := by
  have hd' : Measurable (fun y => ENNReal.ofReal (d y)) := ENNReal.measurable_ofReal.comp hd
  have hf : Measurable (B.indicator (fun y : ℝ => ENNReal.ofReal (y / x))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.div_const x)).indicator hB
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ici (0 : ℝ))) hd' hf]
  change (∫⁻ y, ENNReal.ofReal (d y) * B.indicator (fun z => ENNReal.ofReal (z / x)) y ∂volume.restrict (Ici (0 : ℝ))) = _
  have heq : (fun y : ℝ => ENNReal.ofReal (d y) *
      B.indicator (fun z => ENNReal.ofReal (z / x)) y) =
      B.indicator (fun y => ENNReal.ofReal (d y) * ENNReal.ofReal (y / x)) := by
    funext y
    by_cases h : y ∈ B <;> simp [h]
  rw [heq]
  rw [lintegral_indicator hB, Measure.restrict_restrict hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ici)] with y hy
  rw [mul_comm, ENNReal.ofReal_mul (div_nonneg hy.2 hx.le)]
