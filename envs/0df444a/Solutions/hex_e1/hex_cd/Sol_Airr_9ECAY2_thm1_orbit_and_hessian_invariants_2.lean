-- Prove2me | solution 2 for Airr_9ECAY2.thm1_orbit_and_hessian_invariants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.451909+00:00
-- url     : https://prove2.me/submissions/b98bcdb0-aebb-4072-829e-1e6d2f7ae8e7

import Mathlib
theorem solution :
    (32 : Nat) * 3 = 96 ∧
    (72 : Nat) * 4 = 288 ∧
    (144 : Nat) = 3 * 48 ∧
    (18 : Nat) + 48 + 72 + 144 = 282 ∧
    (378 : Nat) > 0 ∧ (672 : Nat) > 0 ∧ (5328 : Nat) > 0 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
