-- Prove2me | solution 1 for e7_finite_interval_exp_ibp
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:41:29.933592+00:00
-- url     : https://prove2.me/submissions/9a409860-0d0c-4616-b878-09fca47ca906

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(T rate : ℝ) (qf qg : ℝ → ℝ)
    (hqf_cont : ContinuousOn qf (Set.uIcc 0 T))
    (hqf_deriv : ∀ t, t ∈ Set.Ioo (min 0 T) (max 0 T) →
      HasDerivAt qf (qg t) t)
    (hqg_int : IntervalIntegrable qg volume 0 T)
    (hexp_deriv_int : IntervalIntegrable
      (fun t => (-rate) * Real.exp (-rate * t)) volume 0 T) :
    (∫ t in (0 : ℝ)..T,
      qg t * Real.exp (-rate * t) +
        qf t * ((-rate) * Real.exp (-rate * t))) =
      Real.exp (-rate * T) * qf T - qf 0 := by
  have hderiv : ∀ t ∈ Set.Ioo (min 0 T) (max 0 T),
      HasDerivAt (fun t => qf t * Real.exp (-rate * t))
        (qg t * Real.exp (-rate * t) + qf t * ((-rate) * Real.exp (-rate * t))) t := by
    intro t ht
    have h1 := hqf_deriv t ht
    have h2 : HasDerivAt (fun t => Real.exp (-rate * t)) (Real.exp (-rate * t) * (-rate)) t := by
      have := ((hasDerivAt_id t).const_mul (-rate)).exp
      simpa using this
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t => qf t * Real.exp (-rate * t)) (Set.uIcc 0 T) :=
    hqf_cont.mul (by fun_prop)
  have hint : IntervalIntegrable
      (fun t => qg t * Real.exp (-rate * t) + qf t * ((-rate) * Real.exp (-rate * t))) volume 0 T := by
    refine IntervalIntegrable.add ?_ ?_
    · exact hqg_int.mul_continuousOn (by fun_prop)
    · exact (hqf_cont.mul (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hint]
  simp only [mul_zero, neg_mul, neg_zero, Real.exp_zero, mul_one]
  ring
