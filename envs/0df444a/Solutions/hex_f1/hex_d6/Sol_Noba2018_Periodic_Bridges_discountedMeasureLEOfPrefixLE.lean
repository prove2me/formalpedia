-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedMeasureLEOfPrefixLE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:06:34.031136+00:00
-- url     : https://prove2.me/submissions/f333b022-76b0-470f-acfa-d1e7adc83ed4

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ t : ℝ, μ (Iio t) ≤ ν (Iio t)) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(q*t))) ∂μ) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(q*t))) ∂ν := by
  let f : ℝ → ℝ := fun t => Real.exp (-(q*t))
  have hm : Measurable f := by fun_prop
  have hn (m : Measure ℝ) : 0 ≤ᵐ[m] f :=
    Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)
  change (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν
  rw [lintegral_eq_lintegral_meas_lt μ (hn μ) hm.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (hn ν) hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with y hy
  have hy' : 0 < y := hy
  have he : {t : ℝ | y < f t} = Iio (-Real.log y / q) := by
    ext t
    change y < Real.exp (-(q*t)) ↔ t < -Real.log y / q
    rw [lt_div_iff₀ hq]
    conv_lhs => rw [← Real.exp_log hy', Real.exp_lt_exp]
    constructor <;> intro hx <;> nlinarith
  rw [he]
  exact h _
