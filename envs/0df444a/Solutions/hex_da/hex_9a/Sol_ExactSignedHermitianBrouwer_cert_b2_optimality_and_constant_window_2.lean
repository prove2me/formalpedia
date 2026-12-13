-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.cert_b2_optimality_and_constant_window
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.396583+00:00
-- url     : https://prove2.me/submissions/e239267f-6238-4bbb-a3ad-324c876c4cde

import Mathlib
theorem solution :
    ((1 : Nat) ^ 3 * 16 < 27 * 1 ^ 4) ∧
    ((5 : Nat) ^ 3 * 16 < 27 * 3 ^ 4) ∧
    ((7 : Nat) ^ 3 * 16 < 27 * 4 ^ 4) ∧
    ((9 : Nat) ^ 3 * 16 < 27 * 5 ^ 4) ∧
    ((59527 : Nat) ^ 3 * 128 < 27 * 100000 ^ 3) ∧
    (27 * 100000 ^ 3 < (59528 : Nat) ^ 3 * 128) := by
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
