-- Prove2me | solution 2 for YoungMultichainReciprocity.B3_table1_and_m5_exact_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:49.094485+00:00
-- url     : https://prove2.me/submissions/ac988594-02ad-4572-9ae0-bad4788cf22b

import Mathlib
import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity
theorem solution :
    B3Scaled 2 * 648 = 49 * (2 ^ 8 * 3 ^ 8 : Int) ∧
    B3Scaled 3 * 34992 = 1579 * (2 ^ 11 * 3 ^ 11 : Int) ∧
    B3Scaled 4 * 2519424 = 77423 * (2 ^ 14 * 3 ^ 14 : Int) ∧
    B3Scaled 5 * 136048896 = 3078551 * (2 ^ 17 * 3 ^ 17 : Int) := by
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
