-- Prove2me | solution 1 for LefebvreLemmas.ineq_log_le_sub_one_div_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:10.076726+00:00
-- url     : https://prove2.me/submissions/f907aa1c-8c54-4032-ae27-698a52c90dc7

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - 1) / Real.sqrt x := by
  have hp : 0 < x := by linarith
  let t := Real.log x / 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hx) (by norm_num)
  have hs := Real.self_le_sinh_iff.mpr ht
  rw [Real.sinh_eq, Real.exp_neg] at hs
  have he : Real.sqrt x = Real.exp t := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 1
    dsimp [t]
    ring
  have hsq := Real.sq_sqrt hp.le
  rw [he] at hsq ⊢
  apply (le_div_iff₀ (Real.exp_pos t)).2
  have hmul := mul_le_mul_of_nonneg_right hs (Real.exp_pos t).le
  have hi := inv_mul_cancel₀ (Real.exp_pos t).ne'
  have ht' : Real.log x = 2 * t := by dsimp [t]; ring
  rw [ht']
  nlinarith
