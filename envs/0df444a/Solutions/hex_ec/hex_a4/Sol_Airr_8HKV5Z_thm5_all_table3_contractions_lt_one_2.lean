-- Prove2me | solution 2 for Airr_8HKV5Z.thm5_all_table3_contractions_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.590725+00:00
-- url     : https://prove2.me/submissions/b75b2ad0-80ec-4358-b480-8caf39ef5672

import Mathlib
theorem solution :
    (999951 : Nat) < 1000000 ∧
    (999585 : Nat) < 1000000 ∧
    (999971 : Nat) < 1000000 ∧
    (999993 : Nat) < 1000000 ∧
    (999955 : Nat) < 1000000 ∧
    (999521 : Nat) < 1000000 ∧
    (999836 : Nat) < 1000000 ∧
    (999985 : Nat) < 1000000 := by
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
