-- Prove2me | solution 2 for YM211.two_zone_hybrid_ibp_admissibility
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:19.044721+00:00
-- url     : https://prove2.me/submissions/7bf257c0-d89c-4a56-b8ac-d6ce6ece1c69

import Mathlib
import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211
theorem solution :
    (3 * 10000 < 2 * 15707) ∧
    (25 * 25 = 625) ∧
    (12 * (8 * 8) = 768) ∧
    (625 < 768) ∧
    (8 * 8 + 25 * 25 = 689) ∧
    (22 * 22 + 25 * 25 = 1109) ∧
    (484 * 987 < 8 * 1109 * 55) := by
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
