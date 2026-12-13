-- Prove2me | Theorems.hex_0b.hex_c1.Thm_Helfgott_rs110PsiTL_892_920_book
-- name    : Helfgott.rs110PsiTL_892_920_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:01.237488+00:00
-- url     : https://prove2.me/theorems/0bc1ce72-29ba-519a-b287-025d4230b1a9
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 892 ≤ x, x ≤ Real.exp 920].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 892 ≤ x, x ≤ Real.exp 920].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_892_920_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 892 ≤ x → x ≤ Real.exp 920 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
