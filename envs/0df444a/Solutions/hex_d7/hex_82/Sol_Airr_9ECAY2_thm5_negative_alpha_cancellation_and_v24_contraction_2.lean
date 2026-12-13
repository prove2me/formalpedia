-- Prove2me | solution 2 for Airr_9ECAY2.thm5_negative_alpha_cancellation_and_v24_contraction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.849279+00:00
-- url     : https://prove2.me/submissions/79195aee-91ef-44d4-b4d0-6f8893455766

import Mathlib
theorem solution :
    (1068 : Nat) < 1836 ∧
    (657 : Nat) < 1329 ∧
    (18721 : Nat) < 100000 ∧
    (23401 : Nat) < 100000 ∧
    (28081 : Nat) < 100000 ∧
    (32761 : Nat) < 100000 ∧
    (37441 : Nat) < 100000 ∧
    (84 : Nat) < 88 ∧ (88 : Nat) < 93 ∧ (93 : Nat) < 99 ∧ (99 : Nat) < 106 := by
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
