-- Prove2me | Theorems.hex_04.hex_d6.Thm_Helfgott_rs110PsiTL_714_758_book
-- name    : Helfgott.rs110PsiTL_714_758_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:59.290883+00:00
-- url     : https://prove2.me/theorems/04d6301a-505f-59bf-b752-46ca680f2742
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 714 ≤ x, x ≤ Real.exp 758].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 714 ≤ x, x ≤ Real.exp 758].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_714_758_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 714 ≤ x → x ≤ Real.exp 758 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
