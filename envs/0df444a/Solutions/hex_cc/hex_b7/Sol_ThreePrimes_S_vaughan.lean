-- Prove2me | solution 1 for ThreePrimes.S_vaughan
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.542353+00:00
-- url     : https://prove2.me/submissions/0f7eaacc-fc8d-4640-a397-61d1faf6e230

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
import Theorems.hex_1c.hex_66.Thm_ElliottHalberstam_vaughan_identity

section
open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem S_eq_sum_Ioc (N : ℕ) (α : ℝ) : S N α = ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * e (n * α) := by
  rw [S]
  congr 1

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution (N U V : ℕ) (α : ℝ) :
    S N α = ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)
      - ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α) := by
  rw [S_eq_sum_Ioc]
  have hn : ∀ n, (Λ n : ℂ) = (low Λ V n : ℂ) + ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ)
      - ((low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ)
      + ((high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ) := by
    intro n
    have := congrArg (fun f : ArithmeticFunction ℝ ↦ f n) (vaughan_identity U V)
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at this
    rw [this]
    push_cast
    ring
  simp only [hn, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
