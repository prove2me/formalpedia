-- Prove2me | solution 2 for IntervalOrderBalance.single_pivot_sharp_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:43.52269+00:00
-- url     : https://prove2.me/submissions/9d1de9f6-74dd-4498-8cfb-0496c518d548

import Mathlib
import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance
theorem solution (m lb rb : Nat)
    (hlb : 2 ≤ lb) (hlr : lb ≤ rb) (_hrb : rb ≤ m - 1) (hm : 8 ≤ m) :
    4 ≤ m - lb ∨ 4 ≤ rb - 1 := by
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
