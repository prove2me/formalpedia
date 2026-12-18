-- Prove2me | Theorems.hex_20.hex_3d.Thm_CarbonPricingTraffic_proposition_4_1_equilibrium_costs_unique
-- name    : CarbonPricingTraffic.proposition_4_1_equilibrium_costs_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:44:29.967675+00:00
-- url     : https://prove2.me/theorems/203d4c74-f5a0-5607-8e64-3a7c5a1c116b
-- title:
--   Equilibrium costs are unique under a convex potential
-- statement:
--   A cost function $c:\mathbb R^{\mathcal P}\to\mathbb R^{\mathcal P}$ has a **convex potential** $\Phi$ (Definition 4.1) if $\Phi$ is convex and differentiable on the nonnegative orthant $\mathbb R^{\mathcal P}_{\ge0}$ with $\nabla\Phi(x)=c(x)$ for every feasible flow $x\in F$.
--
--   1. If $c$ has a convex potential $\Phi$, then any two Wardrop equilibria $x,y$ for $c$ satisfy
--   $$c(x)=c(y),\qquad \Phi(x)=\Phi(y),\qquad \langle c(x),x\rangle=\langle c(y),y\rangle .$$
--   So every path has the same cost in all equilibria, and the total cost is the same.
--   2. Let the travel times $\tau$ have a convex potential and let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$. Then for every price vector $\lambda$ and all $x,y\in\mathrm{WE}(\lambda)$,
--   $$\tau(x)=\tau(y),$$
--   and for $\lambda=0$ the total travel times coincide, $\langle\tau(x),x\rangle=\langle\tau(y),y\rangle$.
--
--   After Corollary 3.2 the paper remarks that for many practically relevant classes of continuous travel-time functions, the total travel time is the same in all equilibria, so the price of anarchy and the price of stability coincide. Part 1 proves this for every cost function with a convex potential (Beckmann's setting of Proposition 4.1), in the stronger form that the whole cost vector is unique. Part 2 shows that carbon prices preserve this: at a fixed price, all equilibria induce the same travel time on every path.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, remark after Corollary 3.2, p. 17 (total travel time unique among equilibria, PoA = PoS), Definition 4.1 (p. 18) and Proposition 4.1 (p. 19)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Equilibrium costs are unique under a convex potential** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, remark after Corollary 3.2, p. 17:
"for many practically relevant classes of continuous functions, the total travel time is unique
among all equilibria of a given instance, and thus, the PoA and the PoS of such classes
collapse"; with Definition 4.1, p. 18, and Proposition 4.1, p. 19).
(1) If a cost function `c` has a convex potential `Φ` on the nonnegative orthant (Definition 4.1),
then all Wardrop equilibria `x, y` for `c` have the same cost vector `c(x) = c(y)`, the same
potential value and the same total cost `⟨c(x), x⟩ = ⟨c(y), y⟩`.
(2) If the travel times `τ` have a convex potential and the externalities are constant, then for
every price vector `λ` all `x, y ∈ WE(λ)` have the same travel times `τ(x) = τ(y)`; for `λ = 0`
they have the same total travel time `⟨τ(x), x⟩ = ⟨τ(y), y⟩`. -/
theorem proposition_4_1_equilibrium_costs_unique (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) :
    (∀ (c : N.Flow → N.Flow) (Ψ : N.Flow → ℝ), IsConvexPotential N.feasible Ψ c →
      ∀ x y : N.Flow, N.IsWardrop c x → N.IsWardrop c y →
        c x = c y ∧ Ψ x = Ψ y ∧ ∑ ip, c x ip * x ip = ∑ ip, c y ip * y ip) ∧
    ∀ price : J → ℝ, ∀ x ∈ N.WE τ (Inst.constExt g0) price, ∀ y ∈ N.WE τ (Inst.constExt g0) price,
      τ x = τ y ∧ (price = 0 → ∑ ip, τ x ip * x ip = ∑ ip, τ y ip * y ip) := by sorry

end CarbonPricingTraffic
