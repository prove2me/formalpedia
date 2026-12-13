-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t11_dist_corner_sum_diff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:54.903766+00:00
-- url     : https://prove2.me/submissions/7bdbe4e8-9916-4403-89d1-73d48fd4b069

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution (v k : Nat) (h1 : 5 * v >= 2 * k + 2) (h2 : v + 2 >= 2 * k) :
    (5 * v - 2 * k - 2) + (v + 2 - 2 * k) = 6 * v - 4 * k := by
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
