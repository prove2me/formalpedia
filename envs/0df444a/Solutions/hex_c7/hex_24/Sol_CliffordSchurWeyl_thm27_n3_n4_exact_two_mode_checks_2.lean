-- Prove2me | solution 2 for CliffordSchurWeyl.thm27_n3_n4_exact_two_mode_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.41684+00:00
-- url     : https://prove2.me/submissions/60c00672-09be-402b-93af-c59350ee30c1

import Mathlib
import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl
theorem solution :
    (25 * 47 + 8 * 53 = 533 * 3) ∧ (33 * 63 = 693 * 3) ∧
    (25 * 13 + 8 * (-5) = 19 * 15) ∧ (33 * 45 = 99 * 15) ∧
    (25 * 47 * 13 + 8 * 53 * (-5) = 877 * 15) ∧ (33 * 63 * 45 = 6237 * 15) ∧
    (39 * 191 + 16 * 203 = 10697) ∧ (55 * 255 = 14025) ∧
    (39 * 253 + 16 * 141 = 1347 * 9) ∧ (55 * 765 = 4675 * 9) := by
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
