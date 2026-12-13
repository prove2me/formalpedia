-- Prove2me | solution 2 for CartesianWedgeSNF.thm5_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.102711+00:00
-- url     : https://prove2.me/submissions/9599ff55-aecc-4add-b7ee-df5cd6159d9c

import Mathlib
import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF
theorem solution :
    gramProdAux 12 [3, 4] = 432 ∧
    gramProdAux 15 [3, 5] = 2025 ∧
    gramProdAux 8 [2, 2, 2] = 64 ∧
    gramProdAux 18 [2, 3, 3] = 11664 ∧
    gramProdAux 27 [3, 3, 3] = 531441 ∧
    gramProdAux 12 [3, 4] * 17 = 7344 ∧
    gramProdAux 15 [3, 5] * 28 = 56700 ∧
    gramProdAux 8 [2, 2, 2] * 12 = 768 ∧
    gramProdAux 27 [3, 3, 3] * 54 = 28697814 ∧
    (3 * 2 ^ (3 * 3 - 1) = 768) ∧
    (4 * 2 ^ (4 * 4 - 1) = 131072) := by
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
