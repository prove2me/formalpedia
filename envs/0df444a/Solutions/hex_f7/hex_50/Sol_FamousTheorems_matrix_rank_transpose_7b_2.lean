-- Prove2me | solution 2 for FamousTheorems.matrix_rank_transpose_7b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:01:24.771591+00:00
-- url     : https://prove2.me/submissions/8cb906f8-8c9b-494c-8bb3-2d42ddcac7d0

import Mathlib
theorem solution {m n R : Type*} [Fintype m] [Fintype n] [Field R] (A : Matrix m n R) : A.transpose.rank = A.rank := by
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
