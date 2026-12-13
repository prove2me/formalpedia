-- Prove2me | solution 2 for C89cBilinearRefinement.thm_witness_exact_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:03.275638+00:00
-- url     : https://prove2.me/submissions/a2c0f106-2607-4b39-a722-0005438c8e00

import Mathlib
import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement
theorem solution :
    P_hom 2339 924 3263 = g_hom 2339 3263 ∧
    P_hom 2339 924 3263 * C89c_new_den = C89c_new_num * (2 ^ 34 * 3263 ^ 9) := by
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
