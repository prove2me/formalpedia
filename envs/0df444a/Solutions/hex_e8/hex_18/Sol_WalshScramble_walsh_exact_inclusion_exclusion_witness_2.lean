-- Prove2me | solution 2 for WalshScramble.walsh_exact_inclusion_exclusion_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:59.081574+00:00
-- url     : https://prove2.me/submissions/281763d6-7614-4fa9-af3e-0d7ad7f5a297

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble
theorem solution :
    (2 * binom 4 2 - binom 2 1 * binom 2 1 = 8) ∧
    (3 * binom 8 4 - 3 * (binom 4 2 * binom 4 2) + 18 = 120) ∧
    (120 < 2 ^ 7) ∧
    (4 * binom 16 8 - 6 * (binom 8 4 * binom 8 4) + 4 * 1810 - 648 = 28672) ∧
    (28672 * 8 = 7 * 2 ^ 15) ∧
    (5 * 601080390 + 10 * 44916498 + 3140062 =
     10 * 165636900 + 5 * 11979400 + 1741440992) ∧
    (1741440992 + 32 * 79797697 = 2 ^ 32) ∧
    (1741440992 < 2 ^ 31) := by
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
