-- Prove2me | Theorems.hex_29.hex_7c.Thm_CortildKetels2026_grad_sq_le
-- name    : CortildKetels2026.grad_sq_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:40:07.139051+00:00
-- url     : https://prove2.me/theorems/297c392d-2567-5fad-b220-26ded78866bc
-- title:
--   Gradient bound |grad f(x)|^2 <= 2L (f(x) - inf f) for L-smooth f bounded below
-- statement:
--   For L > 0, L-smooth f bounded below and any x: |grad f(x)|^2 <= 2L (f(x) - inf f). This is the step 'applying L-smoothness' in the third case of Theorem 3.1.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proof of Theorem 3.1, third case

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem grad_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf : LSmooth L f) (hb : BddBelow (Set.range f)) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  sorry

end CortildKetels2026
