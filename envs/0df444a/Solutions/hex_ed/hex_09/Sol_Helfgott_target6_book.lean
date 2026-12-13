-- Prove2me | solution 1 for Helfgott.target6_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T13:34:25.547998+00:00
-- url     : https://prove2.me/submissions/89299bbe-904f-438f-958f-e5699ed4522c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_54.hex_32.Thm_Helfgott_target6_book_v2
import Theorems.hex_bf.hex_5f.Thm_Helfgott_rs110PsiThetaLog_book_v2

theorem solution :
((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
  ∀ x : ℝ, Real.exp 22 ≤ x →
    |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
    |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x) →
(∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x) →
(∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
  10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)) →
(∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
  |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) →
(∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 →
  ∑ k ∈ Finset.Icc 2 n, |(ArithmeticFunction.vonMangoldt k : ℝ) - 1| ≤ 2 * ((n : ℝ) - 1)) →
(∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
∀ x : ℝ, 11815 ≤ x →
  |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  intro hA hB hC hD hE hRH
  exact Helfgott.target6_book_v2 Helfgott.rs110PsiThetaLog_book_v2 hB hC hD hE
