-- Prove2me | solution 1 for DenseClusteringDyadicV3.log_convex_ratio_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:49:32.369176+00:00
-- url     : https://prove2.me/submissions/2958765d-76c4-4c84-9296-d018cf0255b6

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_15.hex_39.Thm_DenseClusteringDyadicV3_int_mul_pow
import Theorems.hex_ae.hex_13.Thm_DenseClusteringDyadicV3_int_pow_le_pow
import Theorems.hex_21.hex_df.Thm_DenseClusteringDyadicV3_int_pow_nonneg
import Theorems.hex_fb.hex_2d.Thm_DenseClusteringDyadicV3_int_pow_pos

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution
    (a : Nat → Int)
    (hpos : ∀ m, 0 < a m)
    (hconv : ∀ m, 1 ≤ m → a m * a m ≤ a (m - 1) * a (m + 1)) :
    ∀ n : Nat, 1 ≤ n → a n ^ (n + 1) ≤ a 0 * a (n + 1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : a 1 * a 1 ≤ a 0 * a 2 := hconv 1 (by omega)
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]
      have ha1 : a 1 ^ 1 = a 1 := by rw [Int.pow_succ, Int.pow_zero]; omega
      have ha2 : a 2 ^ 1 = a 2 := by rw [Int.pow_succ, Int.pow_zero]; omega
      have hpow1 : (1 : Int) * a 1 = a 1 := by omega
      rw [hpow1, ha2]
      exact h1
    | succ j =>
      let m := j + 1
      have hm_ge : 1 ≤ m := by omega
      have ih_m : a m ^ (m + 1) ≤ a 0 * a (m + 1) ^ m := ih hm_ge
      have hconv_step : a (m + 1) * a (m + 1) ≤ a m * a (m + 2) := hconv (m + 1) (by omega)
      have hsq_nn : 0 ≤ a (m + 1) * a (m + 1) := Int.mul_nonneg (by have := hpos (m + 1); omega) (by have := hpos (m + 1); omega)
      have hpow_conv : (a (m + 1) * a (m + 1)) ^ (m + 1) ≤ (a m * a (m + 2)) ^ (m + 1) :=
        int_pow_le_pow (a (m + 1) * a (m + 1)) (a m * a (m + 2)) hsq_nn hconv_step (m + 1)
      rw [int_mul_pow, int_mul_pow] at hpow_conv
      have hAm2_pos : 0 ≤ a (m + 2) ^ (m + 1) := int_pow_nonneg (a (m + 2)) (by have := hpos (m + 2); omega) (m + 1)
      have hmul_rhs : a m ^ (m + 1) * a (m + 2) ^ (m + 1) ≤ (a 0 * a (m + 1) ^ m) * a (m + 2) ^ (m + 1) :=
        Int.mul_le_mul_of_nonneg_right ih_m hAm2_pos
      have hchain : a (m + 1) ^ (m + 1) * a (m + 1) ^ (m + 1) ≤ (a 0 * a (m + 1) ^ m) * a (m + 2) ^ (m + 1) :=
        Int.le_trans hpow_conv hmul_rhs
      have hLHS_eq : a (m + 1) ^ (m + 1) * a (m + 1) ^ (m + 1) = a (m + 1) ^ m * a (m + 1) ^ (m + 2) := by
        rw [← Int.pow_add, ← Int.pow_add]
        have hexp : m + 1 + (m + 1) = m + (m + 2) := by omega
        exact congrArg (a (m + 1) ^ ·) hexp
      have hRHS_eq : (a 0 * a (m + 1) ^ m) * a (m + 2) ^ (m + 1) = a (m + 1) ^ m * (a 0 * a (m + 2) ^ (m + 1)) := by grind
      rw [hLHS_eq, hRHS_eq] at hchain
      have hpm_pos : 0 < a (m + 1) ^ m := int_pow_pos (a (m + 1)) (hpos (m + 1)) m
      exact Int.le_of_mul_le_mul_left hchain hpm_pos
