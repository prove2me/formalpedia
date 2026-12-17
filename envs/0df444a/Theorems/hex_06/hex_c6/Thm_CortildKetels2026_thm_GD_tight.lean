-- Prove2me | Theorems.hex_06.hex_c6.Thm_CortildKetels2026_thm_GD_tight
-- name    : CortildKetels2026.thm_GD_tight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:49:11.807169+00:00
-- url     : https://prove2.me/theorems/06c698c7-974d-508c-ab0e-900ae35af060
-- title:
--   Theorem 3.1, tightness: for gamma L in (0, 1] or [2 - mu/L, 2) a quadratic on the real line attains phi(gamma)^K exactly
-- statement:
--   For 0 < mu < L and constant step gamma with gamma L in (0, 1] or in [2 - mu/L, 2), there is an L-smooth PL function on the real line (mu x^2/2 or L x^2/2) and a start x_0 with positive gap such that f(x_K) - inf f = phi(gamma)^K (f(x_0) - inf f) for every K.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 3.1, tightness (proof, last line)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem thm_GD_tight (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ)
    (hreg : γ * L ≤ 1 ∨ (2 - μ / L ≤ γ * L ∧ γ * L < 2)) :
    ∃ f : ℝ → ℝ, LSmooth L f ∧ PLIneq μ f ∧ ∃ x₀ : ℝ, 0 < f x₀ - (⨅ y, f y) ∧
      ∀ K : ℕ, f (gdIter f (fun _ => γ) x₀ K) - (⨅ y, f y) = gdRate L μ γ ^ K * (f x₀ - ⨅ y, f y) := by
  sorry

end CortildKetels2026
