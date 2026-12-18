-- Prove2me | Theorems.hex_34.hex_5c.Thm_CarbonPricingTraffic_theorem_3_4_strict
-- name    : CarbonPricingTraffic.theorem_3_4_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:47:21.861937+00:00
-- url     : https://prove2.me/theorems/345c9f17-af0e-5b9f-a908-ebc412aa3cc2
-- title:
--   Strict Theorem 3.4: $|J|\,\alpha_j/(1-\beta_j)\,B_j$ is strictly implementable when $\tau$ has a convex potential
-- statement:
--   Let the travel times $\tau$ be continuous on $F$ with a convex potential $\Phi$. For each $j$ in a nonempty finite set $J$ of externality classes, let $g_j$ be continuous on $F$ and $(\alpha_j,\beta_j)$-smooth. Then for every strictly feasible budget vector $B$, the relaxed budget
--   $$
--   B'=\Big(|J|\cdot\frac{\alpha_j}{1-\beta_j}\cdot B_j\Big)_{j\in J}
--   $$
--   is **strictly implementable**: there is a price vector $\lambda\ge0$ such that $\mathrm{WE}(\lambda)\neq\emptyset$ and every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le B'_j$ for all $j$.
--
--   For a single externality class this says that $\frac{\alpha}{1-\beta}B$ is strictly implementable. Theorem 3.4 gives the same relaxed budget but only guarantees that *some* equilibrium respects it. When the travel times have a convex potential, the guarantee holds for every equilibrium at a suitable price, and that price is the explicit price of Theorem 4.2. The externalities need no potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.4 (p. 15); Theorem 4.2 and the remark on the relaxation factor |J| (p. 24)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Strict version of Theorem 3.4 for travel times with a convex potential** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.4, p. 15,
and Theorem 4.2 with the remark on the relaxation factor `|J|`, p. 24). Let `τ` be continuous on `F`
with a convex potential `Φ`, and let every `g_j` be continuous on `F` and `(α_j, β_j)`-smooth, with
`J` nonempty. Then for every strictly feasible budget `B`, the budget
`(|J| · α_j/(1 − β_j) · B_j)_j` is strictly implementable. For a single externality class
(`J = Unit`) this says that `α/(1 − β) · B` is strictly implementable, i.e. the conclusion of
Theorem 3.4 holds for every equilibrium at a suitable price. -/
theorem theorem_3_4_strict (N : Inst) {J : Type} [Fintype J] [Nonempty J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j)) (B : J → ℝ)
    (hB : N.StrictlyFeasible g B) :
    N.StrictlyImplementable τ g (fun j => (Fintype.card J : ℝ) * (α j / (1 - β j)) * B j) := by sorry

end CarbonPricingTraffic
