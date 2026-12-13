-- Prove2me | solution 2 for DenseClusteringDyadicV3.cert_ising_2x2_gap_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:39.444674+00:00
-- url     : https://prove2.me/submissions/87a858e4-999d-4e49-90b1-e2e35956f2e5

import Mathlib
import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2
theorem solution :
    let S : Mat2 := ⟨4, -4, -4, 4⟩
    (Mat2.apply S 1 1 = (0, 0)) ∧
    (Mat2.mul S S = Mat2.smul 8 S) ∧
    (normSq2 (Mat2.apply S 1 0) = 32) := by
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
