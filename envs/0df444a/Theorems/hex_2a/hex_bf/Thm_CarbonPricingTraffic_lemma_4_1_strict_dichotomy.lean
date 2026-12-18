-- Prove2me | Theorems.hex_2a.hex_bf.Thm_CarbonPricingTraffic_lemma_4_1_strict_dichotomy
-- name    : CarbonPricingTraffic.lemma_4_1_strict_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:58:38.295827+00:00
-- url     : https://prove2.me/theorems/2abf6218-366b-5805-91a7-086920047355
-- title:
--   Lemma 4.1 dichotomy: strict decrease or interchangeable equilibria
-- statement:
--   Let the travel times $\tau$ have a **convex potential** $\Phi$ (Definition 4.1), and consider a single externality class with constant factors $g^0_{i,p}$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Let $\lambda_1<\lambda_2$ be prices and $x^1\in\mathrm{WE}(\lambda_1)$, $x^2\in\mathrm{WE}(\lambda_2)$. Then exactly one of the following holds:
--
--   1. the total externality **strictly** decreases, $G(x^2)<G(x^1)$; or
--   2. the two equilibria are **interchangeable**:
--   $$\tau(x^1)=\tau(x^2),\qquad G(x^1)=G(x^2),\qquad \langle\tau(x^1),x^1\rangle=\langle\tau(x^2),x^2\rangle,$$
--   and moreover $x^1\in\mathrm{WE}(\lambda_2)$ and $x^2\in\mathrm{WE}(\lambda_1)$.
--
--   Lemma 4.1 states the weak inequality $G(x^1)\ge G(x^2)$. This dichotomy says that a price increase either achieves a strict reduction of the externality, or it changes nothing that matters: the old equilibrium is still an equilibrium at the new price, with the same travel times and the same externality. So the externality is constant on a price interval exactly when one equilibrium serves the whole interval.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 (and Definition 4.1, p. 18); strict version

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Strict monotonicity dichotomy in Lemma 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25: for a single externality class,
a convex potential and constant externalities, `λ₁ < λ₂` implies `G(x₁) ≥ G(x₂)` for
`x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`). Under the same hypotheses, either the total externality strictly
decreases, `G(x₂) < G(x₁)`, or the two equilibria are interchangeable: `τ(x₁) = τ(x₂)`,
`G(x₁) = G(x₂)`, equal total travel time, and `x₁ ∈ WE(λ₂)`, `x₂ ∈ WE(λ₁)`. -/
theorem lemma_4_1_strict_dichotomy (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (hl : l₁ < l₂)
    (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    N.G1 g0 x₂ < N.G1 g0 x₁ ∨
      (τ x₁ = τ x₂ ∧ N.G1 g0 x₁ = N.G1 g0 x₂ ∧
        ∑ ip, τ x₁ ip * x₁ ip = ∑ ip, τ x₂ ip * x₂ ip ∧
        x₁ ∈ N.WE1 τ g0 l₂ ∧ x₂ ∈ N.WE1 τ g0 l₁) := by sorry

end CarbonPricingTraffic
