-- Prove2me | solution 2 for WoodallTropicalFarkas.two_corner_12_incomparable_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.116394+00:00
-- url     : https://prove2.me/submissions/babe80bc-9f56-4e5a-9b83-7cfd178c84f7

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution
    (m10 m12 m20 m21 f0_1 f0_2 f1_1 f1_2 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_2 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_2 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m20 = 3 * b0) :
    (m10 + m12 + m20 + m21) + b1 + b2 + 2 * b3 - (f0_1 + f1_2) =
    (f1_1 - b1 + m21) + (f0_2 - b2 + m12) + b0 := by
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
