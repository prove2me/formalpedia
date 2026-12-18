-- Prove2me | Theorems.hex_23.hex_c1.Thm_CarbonPricingTraffic_lemma_4_1_larger_price_strict
-- name    : CarbonPricingTraffic.lemma_4_1_larger_price_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:19:36.58612+00:00
-- url     : https://prove2.me/theorems/23c17cd2-041a-5ef0-9f33-ddede28e2a89
-- title:
--   Prices above an implementing price strictly implement the budget
-- statement:
--   Assume a single externality class with constant externality factors $g_{i,p}\ge0$, and travel times $\tau$ with a convex potential $\Phi$. Let $B\ge0$ be a budget and suppose that at some price $\lambda_0\ge0$ there is an equilibrium $x^0\in\mathrm{WE}(\lambda_0)$ with $G(x^0)\le B$. Then for every price $\lambda>\lambda_0$:
--
--   1. $\mathrm{WE}(\lambda)\neq\emptyset$;
--   2. every $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le B$;
--   3. hence $B$ is strictly implementable.
--
--   The set of prices for which some equilibrium respects $B$ is therefore upward closed, and every price strictly above one of its elements strictly implements $B$. This is the monotonicity that, as noted after Remark 4.1, allows a binary search for the minimal implementing price, used in Theorem 5.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, p. 25 (paragraph after Remark 4.1, binary search via monotonicity), using Lemma 4.1 and Proposition 4.1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Every larger price strictly implements the budget** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, p. 25, paragraph after
Remark 4.1: monotonicity of the total externality allows a binary search for the minimal implementing
price). Assume `|J| = 1`, `τ` has a convex potential `Φ`, and the externality factors `g_{i,p} ≥ 0`
are constant. If some `x₀ ∈ WE(λ₀)`, `λ₀ ≥ 0`, respects the budget `B ≥ 0`, then for every price
`λ > λ₀` the budget `B` is strictly implementable by `λ`: `WE(λ)` is nonempty and every
`x ∈ WE(λ)` respects `B`. -/
theorem lemma_4_1_larger_price_strict (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (x₀ : N.Flow) (hx₀ : x₀ ∈ N.WE1 τ g0 t₀)
    (hx₀B : N.G1 g0 x₀ ≤ B) (t : ℝ) (ht : t₀ < t) :
    (N.WE1 τ g0 t).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) ∧
      N.StrictlyImplementable τ (N.single g0) (fun _ => B) := by sorry

end CarbonPricingTraffic
