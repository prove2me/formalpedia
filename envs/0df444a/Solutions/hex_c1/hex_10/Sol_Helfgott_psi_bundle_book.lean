-- Prove2me | solution 1 for Helfgott.psi_bundle_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T02:29:26.199845+00:00
-- url     : https://prove2.me/submissions/a3c9ccc3-51d2-4834-ba56-4d4c1e1027ae

import Mathlib
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
import Theorems.hex_60.hex_7f.Thm_Helfgott_sum_vonMangoldt_div_ge_log_low_book
import Theorems.hex_74.hex_f5.Thm_Helfgott_sum_vonMangoldt_le_a14
import Theorems.hex_a2.hex_18.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17
import Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log

open Finset Real

theorem solution :
    (∀ y : ℝ, 0 < y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) < 1.03883 * y) ∧
    (∀ x : ℝ, 1 ≤ x → Real.log x - Real.log (3 / √2) ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n) ∧
    (∀ y : ℝ, 2.5e7 ≤ y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y) ∧
    (∀ y : ℝ, 2.5e7 ≤ y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2) ∧
    (∀ x : ℝ, 1 ≤ x →
        ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact Helfgott.sum_vonMangoldt_lt_book y hy
  · intro x hx; exact Helfgott.sum_vonMangoldt_div_ge_log_low_book x hx
  · intro y hy; exact Helfgott.sum_vonMangoldt_le_a14 y hy
  · intro y hy; exact Helfgott.sum_vonMangoldt_mul_lt_a17 y hy
  · intro x hx; exact Helfgott.sum_vonMangoldt_div_le_log x hx
