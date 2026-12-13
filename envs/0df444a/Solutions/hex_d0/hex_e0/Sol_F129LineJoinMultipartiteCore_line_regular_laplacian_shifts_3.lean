-- Prove2me | solution 3 for F129LineJoinMultipartiteCore.line_regular_laplacian_shifts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:44.736911+00:00
-- url     : https://prove2.me/submissions/f75c70b8-c9f8-4905-bbaa-aeddbe880fe5

import Mathlib
theorem solution (k : Int) :
    ((2 * k - 2) - (-2) = 2 * k) ∧ ((2 * k - 2) + (-2) = 2 * k - 4) := by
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
