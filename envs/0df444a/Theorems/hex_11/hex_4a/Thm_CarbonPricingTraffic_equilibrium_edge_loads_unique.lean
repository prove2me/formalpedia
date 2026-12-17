-- Prove2me | Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique
-- name    : CarbonPricingTraffic.equilibrium_edge_loads_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:27.79257+00:00
-- url     : https://prove2.me/theorems/114a6396-ae98-5969-a46d-3fb5994a44d1
-- title:
--   Equilibrium edge loads and total externality are unique
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, demands $d_i>0$, simple $s_i$–$t_i$ paths $P_i$, edge travel times $c^0_e$ that are continuous and strictly increasing on $[0,\infty)$, edge externalities $g_e\ge0$, and priced edge costs $c^\lambda_e(z)=c^0_e(z)+g_e\lambda$. For a path flow $x$ write $x_e=\sum_{i\in I}\sum_{p\in P_i:\,e\in p}x_{i,p}$ for the load of edge $e$ and $G(x)=\sum_{e\in E}g_e x_e$ for the total externality.
--
--   **Claim.** Fix a price $\lambda\ge0$. If $x$ and $y$ are both Wardrop equilibria for the costs $c^\lambda$, i.e. $x,y\in WE(\lambda)$, then
--   $$
--   x_e=y_e\quad\text{for every edge } e\in E,\qquad\text{and}\qquad G(x)=G(y).
--   $$
--
--   So the edge loads and the total externality $G(x(\lambda))$ of an equilibrium at price $\lambda$ do not depend on which equilibrium is chosen. This is what makes $\lambda\mapsto G(x(\lambda))$ well defined in the binary search of Theorem 5.2.
--
--   **Formalization Note.** Flows are path flows on simple paths (edge lists without repeated nodes); $G(x)$ is `Gx`, defined as $\sum_{(i,p)}\big(\sum_{e\in p}g_e\big)x_{i,p}$, which equals $\sum_e g_e x_e$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32 ('As the corresponding potential function is strictly convex in aggregate edge loads, the edge flows x_e are unique and so are the corresponding total externalities G(x)')

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- Uniqueness of equilibrium edge loads (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32: "the edge flows
`x_e = ∑_i x_{i,e}` are unique and so are the corresponding total externalities `G(x)`"). Any two
Wardrop equilibria for the same price `λ ≥ 0` have the same edge loads and the same total
externality. -/
theorem equilibrium_edge_loads_unique (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t)
    (x y : N.PFlow) (hx : x ∈ N.WEq hN t) (hy : y ∈ N.WEq hN t) :
    (∀ e, N.load x e = N.load y e) ∧ N.Gx x = N.Gx y := by sorry

end CarbonPricingTraffic
