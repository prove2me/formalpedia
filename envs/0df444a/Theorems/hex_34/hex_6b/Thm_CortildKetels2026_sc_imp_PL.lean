-- Prove2me | Theorems.hex_34.hex_6b.Thm_CortildKetels2026_sc_imp_PL
-- name    : CortildKetels2026.sc_imp_PL
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:05:21.779695+00:00
-- url     : https://prove2.me/theorems/346b7d87-4884-54f1-8c02-f2b8619fb907
-- title:
--   Introduction: a mu-strongly convex function satisfies PL with the same parameter mu
-- statement:
--   If f satisfies the strong convexity inequality (SC) with parameter mu > 0, then f is bounded below and satisfies PL with parameter mu.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Section 1, after (SC)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem sc_imp_PL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hsc : StronglyConvexGrad μ f) :
    PLIneq μ f := by
  sorry

end CortildKetels2026
