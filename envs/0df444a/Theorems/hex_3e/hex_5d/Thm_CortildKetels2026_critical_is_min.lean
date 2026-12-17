-- Prove2me | Theorems.hex_3e.hex_5d.Thm_CortildKetels2026_critical_is_min
-- name    : CortildKetels2026.critical_is_min
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:30:16.591733+00:00
-- url     : https://prove2.me/theorems/3e5d7f56-a87b-5cf6-9eaf-ff98867b8dc2
-- title:
--   Introduction: under PL every critical point is a global minimizer
-- statement:
--   If f satisfies PL with mu > 0 and grad f(x) = 0, then f(x) <= f(y) for every y.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Section 1, after (PL)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem critical_is_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hPL : PLIneq μ f) (x : E) (hx : ∇ f x = 0) :
    ∀ y, f x ≤ f y := by
  sorry

end CortildKetels2026
