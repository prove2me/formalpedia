-- Prove2me | solution 1 for Kyprianou.Ch10.Parallel.flow_average_derivative_within
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:15:06.937285+00:00
-- url     : https://prove2.me/submissions/00e6b97d-cce7-4f34-ab7d-d626f212747b

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false


private theorem scalar_of_comp_within {f g H : ℝ → ℝ} {a d c : ℝ} {s : Set ℝ}
    (ha : a ∈ s) (hg : ContinuousWithinAt g s a)
    (hf : HasDerivAt f d (g a)) (hd : d ≠ 0)
    (hH : HasDerivWithinAt H c s a) (heq : f ∘ g =ᶠ[𝓝[s] a] H) :
    HasDerivWithinAt g (c / d) s a := by
  let inv : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹
  have hleft : Function.LeftInverse inv (ContinuousLinearMap.toSpanSingleton ℝ d) := by
    intro z
    simp only [inv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have hlim : Tendsto g (𝓝[s] a) (𝓝[univ] (g a)) := by
    simpa only [nhdsWithin_univ] using hg.tendsto
  have hh := HasFDerivWithinAt.of_comp_of_leftInverse hlim
      hf.hasFDerivAt.hasFDerivWithinAt hH.hasFDerivWithinAt heq hleft ha
  change HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ (c / d)) s a
  have hmap : inv.comp (ContinuousLinearMap.toSpanSingleton ℝ c) =
      ContinuousLinearMap.toSpanSingleton ℝ (c / d) := by
    ext z
    simp [inv, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  rw [← hmap]
  exact hh

theorem solution {u : ℝ → ℝ} {V : ℝ → ℝ} {t d : ℝ}
    (ht : 0 ≤ t) (hu : Continuous u) (hV : HasDerivAt V d (u t))
    (hd : d ≠ 0)
    (havg : ∀ s : ℝ, 0 ≤ s → V (u s) = ∫ r in s..s + 1, u r) :
    HasDerivWithinAt u ((u (t + 1) - u t) / d) (Ici 0) t := by
  let P : ℝ → ℝ := fun s => ∫ r in 0..s, u r
  have hP (s : ℝ) : HasDerivAt P (u s) s :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 s)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hQ : HasDerivAt (fun s => P (s + 1) - P s) (u (t + 1) - u t) t := by
    have hQ1 : HasDerivAt (fun s => P (s + 1)) (u (t + 1)) t := by
      exact (hP (t + 1)).comp_add_const t 1
    exact hQ1.sub (hP t)
  apply scalar_of_comp_within ht hu.continuousWithinAt hV hd hQ.hasDerivWithinAt
  filter_upwards [self_mem_nhdsWithin] with s hs
  change V (u s) = P (s + 1) - P s
  rw [havg s hs]
  exact (intervalIntegral.integral_interval_sub_left
    (hu.intervalIntegrable 0 (s + 1)) (hu.intervalIntegrable 0 s)).symm
