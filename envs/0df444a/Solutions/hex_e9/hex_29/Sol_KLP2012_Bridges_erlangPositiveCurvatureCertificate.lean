-- Prove2me | solution 1 for KLP2012.Bridges.erlangPositiveCurvatureCertificate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:59:09.186314+00:00
-- url     : https://prove2.me/submissions/cef81835-45ea-438e-8ef7-cde11109f8ba

import Mathlib
noncomputable section

theorem solution (A B C u v d : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : 0 ≤ -u * (A * Real.exp (-u*d)) + v * (C * Real.exp (v*d)))
    (hi : 0 < (1+u*d) * (A * Real.exp (-u*d)) +
      (1-v*d) * (C * Real.exp (v*d)) - B)
    (x : ℝ) (hx : 0 ≤ x) :
    0 < A * Real.exp (-u*x) - B + C * Real.exp (v*x) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u*(x-d)))
    (mul_nonneg hA (Real.exp_nonneg (-u*d)))
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v*(x-d)))
    (mul_nonneg hC (Real.exp_nonneg (v*d)))
  have h₃ := mul_nonneg hs hx
  have e₁ : Real.exp (-u*d) * Real.exp (-u*(x-d)) = Real.exp (-u*x) := by
    rw [← Real.exp_add]; congr 1; ring
  have e₂ : Real.exp (v*d) * Real.exp (v*(x-d)) = Real.exp (v*x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [mul_assoc, e₁] at h₁
  simp only [mul_assoc, e₂] at h₂
  linear_combination h₁ + h₂ + h₃ + hi
