-- Prove2me | solution 1 for Helfgott.rs110PsiThetaLog_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T10:21:16.78048+00:00
-- url     : https://prove2.me/submissions/64027b9e-46a7-4320-a023-2f8ea77907f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_67.hex_38.Thm_Helfgott_rs110PsiThetaLog_22_313_book
import Theorems.hex_2e.hex_2f.Thm_Helfgott_rs110PsiThetaLog_313_947_book
import Theorems.hex_fd.hex_45.Thm_Helfgott_rs110PsiThetaLog_ge947_book

import Mathlib

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx
  rcases le_or_gt x (Real.exp 313) with h1 | h1
  · exact Helfgott.rs110PsiThetaLog_22_313_book hRH x hx h1
  · rcases le_or_gt x (Real.exp 947) with h2 | h2
    · exact Helfgott.rs110PsiThetaLog_313_947_book hRH x h1.le h2
    · exact Helfgott.rs110PsiThetaLog_ge947_book hRH x h2.le
