-- Prove2me | solution 1 for LefebvreLemmas.ineq_one_add_inv_pow_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:14.29494+00:00
-- url     : https://prove2.me/submissions/d424470a-4485-41dc-b88a-312f27629df5

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ (1 + 1 / (n : ℝ)) ^ n ∧ (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / n by linarith [one_div_pos.mpr hp]) n
    have he : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [he] at h
    linarith
  · simpa [one_div] using (Real.one_add_inv_pow_le_exp (n := n)).trans_lt Real.exp_one_lt_three
