-- Prove2me | solution 1 for Helfgott.rs110PsiThetaLog_ge947_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T12:41:17.838082+00:00
-- url     : https://prove2.me/submissions/66278c64-9d98-444a-98b7-d0eb2066c141

import Mathlib
import Theorems.hex_65.hex_9f.Thm_Helfgott_rs110PsiTL_947_1300_book
import Theorems.hex_82.hex_eb.Thm_Helfgott_rs110PsiTL_ge1300_book

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 947 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx
  rcases le_or_gt x (Real.exp 1300) with h1 | h1
  · exact Helfgott.rs110PsiTL_947_1300_book hRH x hx h1
  · exact Helfgott.rs110PsiTL_ge1300_book hRH x h1.le
