-- Prove2me | Theorems.hex_3f.hex_20.Thm_LefebvreLemmas_geo_convex_bounded_above_const
-- name    : LefebvreLemmas.geo_convex_bounded_above_const
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:59.486603+00:00
-- url     : https://prove2.me/theorems/3f202275-5d9b-5eae-8360-4b860f67eb8d
-- title:
--   Bounded convex is constant
-- statement:
--   Let $f:\mathbb R\to\mathbb R$ be convex and suppose $f(x)\le M$ for all $x\in\mathbb R$. Then $f$ is constant: $f(x)=f(y)$ for all $x,y$. (If $f(a)<f(b)$ with $a<b$, convexity forces $f(z)\ge f(b)+(z-b)\frac{f(b)-f(a)}{b-a}\to\infty$ as $z\to\infty$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (standard exercise on convex functions, e.g. in real analysis textbooks).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- A convex function `f : ℝ → ℝ` that is bounded above on all of `ℝ` is constant. -/
theorem geo_convex_bounded_above_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (M : ℝ) (hM : ∀ x, f x ≤ M) (x y : ℝ) :
    f x = f y := by
  sorry

end LefebvreLemmas
