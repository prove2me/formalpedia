-- Prove2me | solution 2 for Erdos406.known_examples
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:14:08.95976+00:00
-- url     : https://prove2.me/submissions/92d0bec7-b4d7-4b54-85b0-a8d9bc4b5b48

import Mathlib
theorem solution :
    Nat.digits 3 (2 ^ 0) ⊆ [0, 1] ∧
    Nat.digits 3 (2 ^ 2) ⊆ [0, 1] ∧
    Nat.digits 3 (2 ^ 8) ⊆ [0, 1] := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
