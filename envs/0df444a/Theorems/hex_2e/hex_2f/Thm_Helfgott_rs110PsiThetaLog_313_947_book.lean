-- Prove2me | Theorems.hex_2e.hex_2f.Thm_Helfgott_rs110PsiThetaLog_313_947_book
-- name    : Helfgott.rs110PsiThetaLog_313_947_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T10:08:07.428926+00:00
-- url     : https://prove2.me/theorems/2e2f7132-0b80-5c85-b604-461d6a111792
-- title:
--   Schoenfeld 1976 (5.6b*) for e^313 <= x <= e^947 under finite RH through 1894438.5122 (Rows6 eleven rows).
-- statement:
--   Schoenfeld 1976 (5.6b*) for e^313 <= x <= e^947 under finite RH through 1894438.5122 (Rows6 eleven rows).
-- source:
--   RSBounds/Schoenfeld1976PsiThetaLog.lean::psiThetaLog and Schoenfeld1976Rows22/Rows6/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7* (5.6b*)).

import Mathlib

theorem Helfgott.rs110PsiThetaLog_313_947_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 313 ≤ x → x ≤ Real.exp 947 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
