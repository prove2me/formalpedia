-- Prove2me | Theorems.hex_1a.hex_7b.Thm_CarbonPricingTraffic_section_5_3_market_travel_times_unique
-- name    : CarbonPricingTraffic.section_5_3_market_travel_times_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:51:47.570704+00:00
-- url     : https://prove2.me/theorems/1a7bcd00-160a-5d4a-8761-27bfcca843d0
-- title:
--   All market equilibria share their travel times (convex potential)
-- statement:
--   Let the travel times $\tau$ have a **convex potential** $\Phi$ (Definition 4.1), and let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, for a finite set $J$ of classes.
--
--   1. **Paramonotonicity.** For feasible flows $x,y\in F$,
--   $$\langle\tau(x)-\tau(y),x-y\rangle=0\quad\Longrightarrow\quad\tau(x)=\tau(y).$$
--   2. **Market equilibria share their travel times.** Let $B\in\mathbb R^J$ and let $(x^1,\lambda^1)$ and $(x^2,\lambda^2)$ be market equilibria of the credit scheme $(B,g^0)$, i.e. for $k=1,2$
--   $$\lambda^k\ge0,\qquad x^k\in\mathrm{WE}(\lambda^k),\qquad G_j(x^k)\le B_j,\qquad \lambda^k_j\bigl(G_j(x^k)-B_j\bigr)=0\ \ \forall j,$$
--   possibly with $\lambda^1\ne\lambda^2$. Then
--   $$\tau(x^1)=\tau(x^2),\qquad \Phi(x^1)=\Phi(x^2),\qquad \langle\tau(x^1),x^1\rangle=\langle\tau(x^2),x^2\rangle .$$
--
--   Section 5.3 notes, following Yang and Wang, that the market-equilibrium price of a tradable credit scheme need not be unique. This result shows that the non-uniqueness is harmless for travelers when travel times have a convex potential. Every market equilibrium, at every market price, induces the same travel time on every path and the same total travel time.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes; non-unique market prices, p. 34) and Definition 4.1, p. 18

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **All market equilibria share the travel times under a convex potential** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
pp. 33–34: market equilibria of tradable credit schemes, whose prices need not be unique (p. 34,
after Yang and Wang); with Definition 4.1, p. 18). Let `τ` have a convex potential `Φ` and let the
externalities be constant, `g_{i,p,j} = g0 j (i,p)`.
(1) Paramonotonicity: for feasible `x, y`, `⟨τ(x) − τ(y), x − y⟩ = 0` implies `τ(x) = τ(y)`.
(2) For a budget `B`, any two market equilibria `(x₁, λ¹)` and `(x₂, λ²)` (`λ ≥ 0`, `x ∈ WE(λ)`,
`G(x) ≤ B`, `λ_j (G_j(x) − B_j) = 0`), possibly at different prices, have the same travel times
`τ(x₁) = τ(x₂)`, the same potential value and the same total travel time. -/
theorem section_5_3_market_travel_times_unique (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (B : J → ℝ) :
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) = 0 → τ x = τ y) ∧
    ∀ (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow),
      (∀ j, 0 ≤ l₁ j) → x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → N.Respects (Inst.constExt g0) B x₁ →
      (∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) →
      (∀ j, 0 ≤ l₂ j) → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ → N.Respects (Inst.constExt g0) B x₂ →
      (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) →
      τ x₁ = τ x₂ ∧ Φ x₁ = Φ x₂ ∧ ∑ ip, τ x₁ ip * x₁ ip = ∑ ip, τ x₂ ip * x₂ ip := by sorry

end CarbonPricingTraffic
