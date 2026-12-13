-- Prove2me | solution 2 for PaleyCyclotomicSNFCore.t13_gp_quartic_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:17.382663+00:00
-- url     : https://prove2.me/submissions/50d1b481-7e0a-4d50-9a48-f4ab84db984c

import Mathlib
import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore
theorem solution : 12 + 1 + 3 + 1 = 17 ∧ 20 + 11 + 9 + 1 = 41 ∧ 54 + 1 + 17 + 1 = 73 := by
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
