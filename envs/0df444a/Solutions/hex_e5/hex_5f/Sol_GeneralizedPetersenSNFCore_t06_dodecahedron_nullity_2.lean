-- Prove2me | solution 2 for GeneralizedPetersenSNFCore.t06_dodecahedron_nullity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:37:33.877364+00:00
-- url     : https://prove2.me/submissions/6dc8b94c-d213-47dc-9a0d-e8d6165e1672

import Mathlib
import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore
theorem solution :
    nullityGP2A 10 = 4 ∧ gp2RankA 10 = 16 := by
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
