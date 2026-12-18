-- Prove2me | Theorems.hex_36.hex_b3.Thm_CarbonPricingTraffic_section_4_3_equilibrium_travel_times_continuous
-- name    : CarbonPricingTraffic.section_4_3_equilibrium_travel_times_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:55:07.783839+00:00
-- url     : https://prove2.me/theorems/36b3f530-7a6e-5049-8f5d-f6c6ffe75d1a
-- title:
--   Equilibrium travel times depend continuously on the price (convex potential)
-- statement:
--   Let the travel times $\tau$ be continuous on the set $F$ of feasible flows and have a **convex potential** (Definition 4.1). Let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, for a finite set $J$ of classes. Then there is a **continuous** map $T:\mathbb R^J\to\mathbb R^{\mathcal P}$ such that for every price vector $\lambda$:
--
--   1. $\mathrm{WE}(\lambda)\ne\emptyset$, and
--   2. every Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ has travel times $\tau(x)=T(\lambda)$.
--
--   The equilibrium flow $x(\lambda)$ need not be unique: whole faces of $F$ may consist of equilibria. Nevertheless the travel times that the equilibria induce are uniquely determined by the price and vary continuously with it. This gives a well-defined, continuous travel-time curve $\lambda\mapsto T(\lambda)$, a counterpart for travel times of the equilibrium curve $\lambda\mapsto x(\lambda)$ asked for in Question 4 of the paper, which does not require a selection of equilibria.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, Question 4 (p. 5; the equilibrium curve), Definition 4.1 (p. 18) and Section 4.3 (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Equilibrium travel times depend continuously on the price** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, Question 4, p. 5, and
the equilibrium curve `λ ↦ x(λ)` of Sections 4.3 and 5, for travel times with a convex potential,
Definition 4.1, p. 18). Let `τ` be continuous on `F` with a convex potential and let the
externalities be constant, `g_{i,p,j} = g0 j (i,p)`. Then there is a continuous map
`T : ℝ^J → ℝ^P` such that every Wardrop equilibrium `x ∈ WE(λ)` has travel times `τ(x) = T(λ)`.
So although `WE(λ)` need not be a single flow, the equilibrium travel times are a continuous
function of the price vector. -/
theorem section_4_3_equilibrium_travel_times_continuous (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) :
    ∃ T : (J → ℝ) → N.Flow, Continuous T ∧
      ∀ l : J → ℝ, (N.WE τ (Inst.constExt g0) l).Nonempty ∧
        ∀ x ∈ N.WE τ (Inst.constExt g0) l, τ x = T l := by sorry

end CarbonPricingTraffic
