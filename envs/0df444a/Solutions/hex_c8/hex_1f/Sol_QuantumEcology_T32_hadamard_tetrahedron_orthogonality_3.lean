-- Prove2me | solution 3 for QuantumEcology.T32_hadamard_tetrahedron_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.790566+00:00
-- url     : https://prove2.me/submissions/853cd3ab-bd7e-49ac-be15-8c1e2baed54a

import Mathlib
theorem solution :
    ((1 : Int)*1 + 1*1 + 1*1 + 1*1 = 4) ∧
    ((1 : Int)*1 + 1*1 + 1*(-1) + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*1 + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*(-1) + 1*1 = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*1 + (-1)*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*(-1) + (-1)*1 = 0) ∧
    ((1 : Int)*1 + (-1)*(-1) + 1*(-1) + (-1)*1 = 0) := by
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
