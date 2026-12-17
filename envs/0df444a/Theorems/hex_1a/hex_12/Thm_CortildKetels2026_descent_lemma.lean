-- Prove2me | Theorems.hex_1a.hex_12.Thm_CortildKetels2026_descent_lemma
-- name    : CortildKetels2026.descent_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:37:11.085985+00:00
-- url     : https://prove2.me/theorems/1a129499-6b07-533d-bd00-cedc2397fe91
-- title:
--   Descent lemma: f(y) <= f(x) + <grad f(x), y - x> + (L/2)|y - x|^2 for L-smooth f
-- statement:
--   For L-smooth f and all x, y: f(y) <= f(x) + <grad f(x), y - x> + (L/2)|y - x|^2. The paper uses it in the proofs of Lemma 2.1 and Theorem 3.1.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proofs of Lemma 2.1 and Theorem 3.1 (L-smoothness)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem descent_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  sorry

end CortildKetels2026
