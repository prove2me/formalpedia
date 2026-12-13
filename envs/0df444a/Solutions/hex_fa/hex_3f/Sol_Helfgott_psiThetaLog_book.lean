-- Prove2me | solution 1 for Helfgott.psiThetaLog_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T09:42:57.274847+00:00
-- url     : https://prove2.me/submissions/9df11563-b2c1-435f-86d8-8fc119735c4e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_e6.hex_24.Thm_Helfgott_rs110PsiThetaLog_book

theorem solution
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) :
    ∀ x : ℝ, Real.exp 22 ≤ x →
      |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x :=
  Helfgott.rs110PsiThetaLog_book hRH
