-- Prove2me | solution 2 for QuantumChemotaxis.T28_erasure_cubic_c_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.911166+00:00
-- url     : https://prove2.me/submissions/ccbf47de-7b70-4875-bcfb-6b7479785156

import Mathlib
theorem solution :
    ((64 * 3443 * 3443 * 3443 - 325 * 3443 * 3443 * 1000 +
      416 * 3443 * 1000000 - 192 * 1000000000 : Int) < 0) ∧
    ((64 * 3444 * 3444 * 3444 - 325 * 3444 * 3444 * 1000 +
      416 * 3444 * 1000000 - 192 * 1000000000 : Int) > 0) := by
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
