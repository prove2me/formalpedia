-- Prove2me | solution 3 for LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:40.758132+00:00
-- url     : https://prove2.me/submissions/b110aed1-ac2b-4ca2-b70b-6ffa79b7eeb1

import Mathlib
import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery
theorem solution (n n1 k : Nat)
    (hn1 : n1 ≤ n) (hk : n - n1 < k) (hkn : k ≤ n) :
    0 < k - (n - n1) ∧ k - (n - n1) ≤ n1 := by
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
