-- Prove2me | Theorems.hex_3b.hex_99.Thm_CarbonPricingTraffic_lemma_4_1_potential_countable_ambiguity
-- name    : CarbonPricingTraffic.lemma_4_1_potential_countable_ambiguity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:57:48.218036+00:00
-- url     : https://prove2.me/theorems/3b9959ce-a78b-5b74-935e-66e571889fb4
-- title:
--   Externality and travel-time potentials of equilibria are unique outside countably many prices
-- statement:
--   Consider a traffic network with a single externality class ($|J|=1$). Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ (not necessarily constant) have a convex potential $\Psi$ on the set $F$ of feasible flows. For a price $\lambda\ge0$ let $\mathrm{WE}(\lambda)$ be the set of Wardrop equilibria for the priced cost $\tau+\lambda g$.
--
--   Then the set of ambiguous prices
--   $$
--   \Lambda_{\mathrm{amb}}=\bigl\{\lambda\ge0:\ \exists\,x,y\in\mathrm{WE}(\lambda)\ \text{with}\ \Psi(x)\ne\Psi(y)\ \text{or}\ \Phi(x)\ne\Phi(y)\bigr\}
--   $$
--   is countable. Equivalently, for all prices $\lambda\ge0$ outside a countable set, every Wardrop equilibrium at price $\lambda$ has the same externality potential and the same travel-time potential.
--
--   For constant externality factors $\Psi$ is the total externality $G$, so this extends to non-constant externalities the observation that the equilibrium total externality is a well-defined monotone function of the price except at countably many prices. Together with the monotonicity of $\Psi$ in $\lambda$, it makes $\lambda\mapsto\Psi(x(\lambda))$ a nonincreasing function defined up to countably many jumps.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and Example 4.3 (pp. 25-26); generalization to non-constant externalities with a convex potential

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Countably many ambiguous prices for the externality potential** (generalization of the
uniqueness discussion after Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, p. 25, to non-constant externalities). Assume `|J| = 1`, `τ` has
a convex potential `Φ` and the externality function `g` has a convex potential `Ψ`. Then for all but
countably many prices `λ ≥ 0`, all Wardrop equilibria in `WE(λ)` have the same externality potential
`Ψ` and the same travel-time potential `Φ`. -/
theorem lemma_4_1_potential_countable_ambiguity (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    Set.Countable {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      ∃ y ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≠ Ψ y ∨ Φ x ≠ Φ y} := by sorry

end CarbonPricingTraffic
