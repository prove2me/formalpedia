-- Prove2me | solution 2 for YM195.thm1_d4_orbit_and_star_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.481256+00:00
-- url     : https://prove2.me/submissions/bc707c67-48e5-4045-af94-d23f8f6ee47a

import Mathlib
theorem solution :
    (18 + 48 + 72 + 144 = 282) ∧
    (6 + 16 + 24 + 48 = 94) ∧
    (3 * 32 = 12 * 8) ∧
    (4 * 18 = 12 * 6) ∧
    (4 * 48 = 12 * 16) ∧
    (4 * 72 = 12 * 24) ∧
    (4 * 144 = 12 * 48) := by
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
