-- Prove2me | Theorems.hex_31.hex_e4.Thm_CarbonPricingTraffic_lemma_4_1_equal_externality
-- name    : CarbonPricingTraffic.lemma_4_1_equal_externality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:57:53.443434+00:00
-- url     : https://prove2.me/theorems/31e43210-5748-5522-9c64-ea280e417c72
-- title:
--   Lemma 4.1 (equality case): equal externality gives a common equilibrium on $[\lambda_1,\lambda_2]$
-- statement:
--   Assume a single externality class with constant externality factors $g_{i,p}$, and travel times $\tau$ with a convex potential $\Phi$ on the feasible set $F$. Let $0\le\lambda_1\le\lambda_2$, $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$, and suppose the total externalities coincide:
--   $$
--   G(x^1)=G(x^2).
--   $$
--   Then:
--
--   1. $\Phi(x^1)=\Phi(x^2)$;
--   2. both $x^1$ and $x^2$ are Wardrop equilibria for every price $\lambda\in[\lambda_1,\lambda_2]$.
--
--   This sharpens Lemma 4.1, which only gives $G(x^1)\ge G(x^2)$ and $\Phi(x^1)\le\Phi(x^2)$. It describes the flat parts of the total-externality curve $\lambda\mapsto G(x(\lambda))$: on a price interval where the total externality does not change, a single flow can serve as the equilibrium throughout. No sign assumption on the externality factors is needed.
-- source:
--   Strengthening of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Lemma 4.1, equality case** (strengthening of Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof, p. 25). Assume `|J| = 1`,
`τ` has a convex potential `Φ` and all `g_{i,p}` are constant. Let `0 ≤ λ₁ ≤ λ₂`, `x₁ ∈ WE(λ₁)` and
`x₂ ∈ WE(λ₂)` with equal total externality `G(x₁) = G(x₂)`. Then `Φ(x₁) = Φ(x₂)`, and both `x₁` and
`x₂` are Wardrop equilibria for every price `λ ∈ [λ₁, λ₂]`. -/
theorem lemma_4_1_equal_externality (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 t₁) (hx₂ : x₂ ∈ N.WE1 τ g0 t₂) (hG : N.G1 g0 x₁ = N.G1 g0 x₂) :
    Φ x₁ = Φ x₂ ∧ ∀ t ∈ Set.Icc t₁ t₂, x₁ ∈ N.WE1 τ g0 t ∧ x₂ ∈ N.WE1 τ g0 t := by sorry

end CarbonPricingTraffic
