-- Prove2me | solution 3 for QuantumSchrijver.thm_master_ordering_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:29.554752+00:00
-- url     : https://prove2.me/submissions/0b4035f6-4eca-4ab2-8a98-b34462e7ed72

import Mathlib
theorem solution :
    (4 : Int) * 256 < 421 * 3 ∧
    (421 : Int) * 3 < 5 * 256 ∧
    (5 : Int) * 4 < 7 * 3 ∧
    (7 : Int) * 27 < 52 * 4 ∧
    (52 : Int) < 2 * 27 := by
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
