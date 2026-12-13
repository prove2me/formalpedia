-- Prove2me | solution 2 for HigherDimSparseRulers.endpoint_atom_product_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:39.244007+00:00
-- url     : https://prove2.me/submissions/02490f75-d513-48f2-8c91-da4324ba7d97

import Mathlib
import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers
theorem solution
    (p_num p_den : Nat) (hden : 0 < p_den)
    (hbudget : 2 * p_num * 121723 * 1000000 ≤ 2310 * p_den * 100000) :
    p_num * 100000 < 95 * p_den := by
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
