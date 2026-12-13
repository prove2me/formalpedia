-- Prove2me | solution 3 for MitoAtpModulationCert.proton_leak_adjusted_ocr_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.262745+00:00
-- url     : https://prove2.me/submissions/798a589e-6e26-453c-a719-52c69775886b

import Mathlib
theorem solution (J_coupled J_leak J_total dJ : Int)
    (hSum : J_total = J_coupled + J_leak)
    (hLeak : 4 * J_leak <= J_total)
    (hBoost : 10 * dJ = J_coupled) :
    3 * J_total <= 4 * J_coupled /\
    3 * J_total <= 40 * dJ := by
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
