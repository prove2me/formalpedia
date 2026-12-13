-- Prove2me | solution 2 for UniversalHermitianLaplacianEnergy.cert_universal_constants_5dec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:15.860957+00:00
-- url     : https://prove2.me/submissions/63f6e1de-f8d3-4b6f-a717-19e59407c80f

import Mathlib
theorem solution :
    (296295 * 27 < 8 * 1000000 ∧ 8 * 1000000 < 296305 * 27) ∧
    (105465 * 256 < 27 * 1000000 ∧ 27 * 1000000 < 105475 * 256) := by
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
