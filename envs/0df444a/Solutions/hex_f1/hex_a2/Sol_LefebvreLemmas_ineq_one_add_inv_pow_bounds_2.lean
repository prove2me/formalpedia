-- Prove2me | solution 2 for LefebvreLemmas.ineq_one_add_inv_pow_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:59.285517+00:00
-- url     : https://prove2.me/submissions/1f5a19f7-e161-4a54-a2cc-42ee45a20c59

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ (1 + 1 / (n : ℝ)) ^ n ∧ (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (n : ℝ) by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith) n
    have e : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [e] at hb
    linarith
  · have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / (n : ℝ)) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    rw [← Real.exp_nat_mul] at h1
    have e : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [e] at h1
    have h2 := Real.exp_one_lt_d9
    linarith
