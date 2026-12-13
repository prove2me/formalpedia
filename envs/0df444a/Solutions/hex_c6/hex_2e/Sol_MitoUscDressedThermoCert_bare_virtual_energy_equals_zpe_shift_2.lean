-- Prove2me | solution 2 for MitoUscDressedThermoCert.bare_virtual_energy_equals_zpe_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:03.440022+00:00
-- url     : https://prove2.me/submissions/6a96f771-fa30-4c94-bbe4-e9d22a870bb9

import Mathlib
theorem solution (S w0 : Int) :
    (S - 2 * w0) = (S - 2 * w0) /\
    2 * (S - 2 * w0) = (S - 2 * w0) + (S - 2 * w0) := by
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
