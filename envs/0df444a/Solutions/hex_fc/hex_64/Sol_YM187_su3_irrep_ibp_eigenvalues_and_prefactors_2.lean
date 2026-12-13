-- Prove2me | solution 2 for YM187.su3_irrep_ibp_eigenvalues_and_prefactors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.312986+00:00
-- url     : https://prove2.me/submissions/c94d3c81-b430-45e3-bafb-69f15205a9b6

import Mathlib
theorem solution :
    (3 * 3 - 1 = 8) ∧
    (8 * 1 = 8) ∧
    (6 * 3 = 18) ∧
    (20 * 1 = 20) ∧
    -- Exact 2-step IBP denominators:
    -- (3/8)*(1/6) = 1/16; (1/16)*(1/6) = 1/96; (1/16)*(3/20) = 3/320; (3/8)*(1/3) = 1/8
    (3 * 1 * 16 = 8 * 6) ∧
    (16 * 6 = 96) ∧
    (16 * 20 = 320) ∧
    (3 * 1 * 8 = 8 * 3) ∧
    -- Exact Haar trace coefficient: (3/8) * (4/9) = 1/6, and (3/8)*(2/3) = 1/4 = Poincare
    (3 * 4 * 6 = 8 * 9) ∧
    (3 * 2 * 4 = 8 * 3) := by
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
