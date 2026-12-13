-- Prove2me | solution 2 for Conway99Terwilliger.order3_fixed_point_srg33_impossible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:51.295001+00:00
-- url     : https://prove2.me/submissions/2bd41300-de4f-4694-bc09-cfd8d4cba1b1

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    (1 + 2 * 1 * 1 : Nat) = 3 ∧
    (1 + 2 * 4 * 4 : Nat) = 33 ∧
    (88 : Nat) % 5 ≠ 0 := by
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
