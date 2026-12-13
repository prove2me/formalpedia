-- Prove2me | solution 2 for NonAbelianADERicciChasms.su2_axis_moment_pauli_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:19.021659+00:00
-- url     : https://prove2.me/submissions/cc2af494-e92a-4ab9-9ee3-2679ffdafb02

import Mathlib
import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms
theorem solution (mu1 mu2 mu3 : Int) :
    ((mu2 + mu3) + (mu1 + mu3) - (mu1 + mu2) = 2 * mu3)
    ∧ ((mu1 + mu3) + (mu1 + mu2) - (mu2 + mu3) = 2 * mu1)
    ∧ ((mu2 + mu3) + (mu1 + mu2) - (mu1 + mu3) = 2 * mu2) := by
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
