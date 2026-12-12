-- Prove2me | solution 1 for MindUploadingTheory.eligibility_discounted_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:47:58.968158+00:00
-- url     : https://prove2.me/submissions/78599d52-5780-489e-8bcb-b9dedb634edf

import Mathlib

theorem solution
    (τ D T : ℝ) (hτ : 0 < τ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (d : ℝ → ℝ) (hd : ContinuousOn d (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, |d t| ≤ D) :
    |∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)| ≤ D * τ := by
  have hint : ∫ t in (0:ℝ)..T, D * Real.exp (-t / τ) = D * (τ * (1 - Real.exp (-T / τ))) := by
    have hd : ∀ s ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun s : ℝ => D * (-τ * Real.exp (-s / τ))) (D * Real.exp (-s / τ)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s / τ)) (Real.exp (-s / τ) * (-1 / τ)) s := by
        have := ((hasDerivAt_id s).neg.div_const τ).exp
        simpa using this
      refine (h1.const_mul (-τ)).const_mul D |>.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp; ring
    · apply Continuous.intervalIntegrable; fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := 0) (b := T) (f := fun t => d t * Real.exp (-t / τ)) (g := fun t => D * Real.exp (-t / τ)) hT
    (by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hbound t ht') (Real.exp_pos _).le)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [Real.norm_eq_abs, hint] at h
  refine h.trans ?_
  have := Real.exp_pos (-T / τ)
  nlinarith [mul_nonneg hD hτ.le, mul_nonneg (mul_nonneg hD hτ.le) this.le]
