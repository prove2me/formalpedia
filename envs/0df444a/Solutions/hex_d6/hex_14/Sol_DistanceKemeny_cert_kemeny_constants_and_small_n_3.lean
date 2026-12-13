-- Prove2me | solution 3 for DistanceKemeny.cert_kemeny_constants_and_small_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.927594+00:00
-- url     : https://prove2.me/submissions/c75cda02-026d-43a9-adf0-3b416a91ce78

import Mathlib
import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution :
    (1 : Int) * 16 < 3 * 6 ∧
    (3 : Int) * 6 - 1 * 16 = 2 ∧
    (3 : Int) * 4 < 1 * 16 ∧
    (720000 : Int) < 849 * 849 ∧
    (27 : Int) * 2 < 3 * 20 ∧
    (7 : Int) * 2 < 5 * 3 ∧
    (23 : Int) * 2 < 7 * 7 ∧
    (77 : Int) * 2 < 9 * 18 ∧
    (557 : Int) * 2 < 9 * 130 := by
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
