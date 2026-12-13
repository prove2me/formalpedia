-- Prove2me | solution 2 for BiasedGraphLorentzianWall.character_orthogonality_average_eq_wall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:35.677522+00:00
-- url     : https://prove2.me/submissions/9cd28e2d-cc5f-4cab-ba0a-cf65c6d097f1

import Mathlib
theorem solution (m S : Int) (horth : 1 + S = 0) :
    2 * (m - 1) - 2 * S = 2 * m := by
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
