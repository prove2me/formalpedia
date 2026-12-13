-- Prove2me | solution 2 for HypergraphSreChasm.gl7_alpha3_exact_cross_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.070496+00:00
-- url     : https://prove2.me/submissions/9e8fc268-99b2-44ee-835a-b29064c8fdb4

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 * 524288 + 11811 * 94208 + 2314956 * 32768 + 45354240 * 16928
      + 59527440 * 13568 + 21165312 * 10208 + 1763776 * 20288 + 2222357760 * 8768
      + 17778862080 * 6128 + 238109760 * 6848 + 444471552 * 4928
      + 13545799680 * 5168 : Nat) * 134217728 = 2 ^ 35 * 524288 * 1521143 := by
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
