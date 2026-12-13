-- Prove2me | solution 2 for PaleyCyclotomicSNFCore.t05_p29_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:09.971382+00:00
-- url     : https://prove2.me/submissions/f7dd7c85-94e1-4c96-8a3f-09e9678b1081

import Mathlib
import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore
theorem solution : 15 + 13 + 1 = 29 ∧ paleyTq 29 = 5 ∧ paleyPer 29 = 42 := by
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
