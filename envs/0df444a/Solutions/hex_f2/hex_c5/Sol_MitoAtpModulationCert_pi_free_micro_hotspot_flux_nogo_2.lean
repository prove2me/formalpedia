-- Prove2me | solution 2 for MitoAtpModulationCert.pi_free_micro_hotspot_flux_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.238054+00:00
-- url     : https://prove2.me/submissions/cc887cfc-121e-465f-be52-d55ea190aa06

import Mathlib
theorem solution (kappa_th dT R I_micro : Int)
    (_hR : 0 < R) (hDef : I_micro * R = 4 * kappa_th * dT) :
    4 * kappa_th * dT = I_micro * R /\
    4 * 3 * 153 * 2000000 = 5 * 100 * 7344000 /\
    7340000 < 7344000 := by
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
