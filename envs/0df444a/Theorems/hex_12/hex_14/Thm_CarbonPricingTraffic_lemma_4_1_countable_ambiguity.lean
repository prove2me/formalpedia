-- Prove2me | Theorems.hex_12.hex_14.Thm_CarbonPricingTraffic_lemma_4_1_countable_ambiguity
-- name    : CarbonPricingTraffic.lemma_4_1_countable_ambiguity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:26:01.583107+00:00
-- url     : https://prove2.me/theorems/12144490-7b3d-56d1-9843-1676be82410a
-- title:
--   Total externality of equilibria is unique at all but countably many prices
-- statement:
--   Assume a single externality class with constant externality factors $g_{i,p}\ge0$, and travel times $\tau$ with a convex potential $\Phi$. Example 4.2 shows that at a fixed price $\lambda$ different Wardrop equilibria may have different total externality $G$. This happens only rarely: the set
--   $$
--   \bigl\{\lambda\ge0:\ \exists\,x,y\in\mathrm{WE}(\lambda)\ \text{with}\ G(x)\neq G(y)\bigr\}
--   $$
--   is countable. Hence for all but countably many prices $\lambda\ge0$, the total externality $G(x)$ is the same for every $x\in\mathrm{WE}(\lambda)$, and the curve $\lambda\mapsto G(x(\lambda))$ is well defined independently of the choice of equilibrium.
--
--   This is a consequence of the monotonicity in Lemma 4.1.
-- source:
--   Consequence of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 (cf. Example 4.2, p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Total externality is unique at all but countably many prices** (consequence of Lemma 4.1 of
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
p. 25; cf. Example 4.2, p. 25, where it is not unique at one price). Assume `|J| = 1`, `τ` has a
convex potential `Φ` and the externality factors `g_{i,p} ≥ 0` are constant. Then the set of prices
`λ ≥ 0` at which two Wardrop equilibria in `WE(λ)` have different total externality is countable. -/
theorem lemma_4_1_countable_ambiguity (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    Set.Countable {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t,
      N.G1 g0 x ≠ N.G1 g0 y} := by sorry

end CarbonPricingTraffic
