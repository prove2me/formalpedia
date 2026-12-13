-- Prove2me | solution 1 for ThreePrimes.norm_lowconv_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:29.68158+00:00
-- url     : https://prove2.me/submissions/cf718094-602b-41e9-be04-7268387b7813

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution (U V m : ℕ) :
    |(low (μ : ArithmeticFunction ℝ) U * low Λ V) m| ≤ Real.log m := by
  rw [mul_apply, ← vonMangoldt_sum, ← Nat.sum_divisorsAntidiagonal' (f := fun _ b ↦ Λ b)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, low_apply, low_apply]
  have h1 : |(if x.1 ≤ U then (μ : ArithmeticFunction ℝ) x.1 else 0)| ≤ 1 := by
    split_ifs
    · rw [intCoe_apply]; exact_mod_cast abs_moebius_le_one
    · simp
  have h2 : |(if x.2 ≤ V then Λ x.2 else 0)| ≤ Λ x.2 := by
    split_ifs
    · rw [abs_of_nonneg vonMangoldt_nonneg]
    · simp [vonMangoldt_nonneg]
  calc _ ≤ 1 * Λ x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Λ x.2 := one_mul _
