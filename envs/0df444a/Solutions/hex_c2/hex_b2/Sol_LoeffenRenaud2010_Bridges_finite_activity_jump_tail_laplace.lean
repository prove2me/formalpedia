-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_activity_jump_tail_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:22:46.663609+00:00
-- url     : https://prove2.me/submissions/19099e44-6960-414f-9be7-485d05b0847b

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ) (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * (ν (Iio (-x))).toReal) =
    ∫ y in Iio (0 : ℝ), (1 - Real.exp (θ*y))/θ ∂ν := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (x y : ℝ) : ℝ := if y < -x then Real.exp (-θ*x) else 0
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 < -p.1} :=
    measurableSet_lt measurable_snd measurable_fst.neg
  have he : IntegrableOn (fun x : ℝ => Real.exp (-θ*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
  have HF : Integrable (Function.uncurry F) (μ.prod ν) := by
    change Integrable ({p : ℝ × ℝ | p.2 < -p.1}.indicator
      (fun p : ℝ × ℝ => Real.exp (-θ*p.1))) (μ.prod ν)
    exact (he.integrable.comp_fst ν).indicator hs
  have hf (x : ℝ) : (∫ y, F x y ∂ν) = Real.exp (-θ*x) * (ν (Iio (-x))).toReal := by
    change (∫ y, (Iio (-x)).indicator (fun _ => Real.exp (-θ*x)) y ∂ν) = _
    rw [MeasureTheory.integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  have hminus (y : ℝ) (hy : y < 0) :
      (∫ x, F x y ∂μ) = (1-Real.exp (θ*y))/θ := by
    have H (x : ℝ) : F x y = (Iio (-y)).indicator (fun x => Real.exp (-θ*x)) x := by
      have hh : y < -x ↔ x < -y := by constructor <;> intro H <;> linarith
      simp [F,Set.indicator,hh]
    simp_rw [H]
    rw [show μ = volume.restrict (Ioi (0 : ℝ)) from rfl, setIntegral_indicator measurableSet_Iio]
    have hS : Ioi (0 : ℝ) ∩ Iio (-y) = Ioo 0 (-y) := rfl
    rw [hS, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_pos.mpr hy).le]
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-θ*x)/(-θ)) (Real.exp (-θ*x)) x := by
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hθ.ne')]
        using (((hasDerivAt_id x).const_mul (-θ)).exp.div_const (-θ))
    have hc : Continuous (fun x : ℝ => Real.exp (-θ*x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable 0 (-y))]
    simp only [mul_zero,Real.exp_zero]
    rw [show -θ * -y = θ*y by ring]
    ring
  have hplus (y : ℝ) (hy : 0 ≤ y) : (∫ x, F x y ∂μ) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hxn : 0 < x := hx
    have hn : ¬ y < -x := by linarith
    simp [F,hn]
  simp_rw [← hf]
  rw [show volume.restrict (Ioi (0 : ℝ)) = μ from rfl, integral_integral_swap HF,
    ← MeasureTheory.integral_indicator measurableSet_Iio]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  by_cases hy : y < 0
  · simpa [hy, Set.indicator] using hminus y hy
  · simpa [hy, Set.indicator] using hplus y (le_of_not_gt hy)
