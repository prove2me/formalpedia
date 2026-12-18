-- Prove2me | Theorems.hex_1e.hex_7a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_optimal
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_iff_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:10:02.395474+00:00
-- url     : https://prove2.me/theorems/1e7a5e75-7872-5bbe-ab1f-87c1a7344d8c
-- title:
--   Tradable credits: market equilibrium flows are exactly the optima of $\min\{\Phi(y): G(y)\le B\}$
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$ on the set $F$ of feasible flows, and let $(B,g)$ be a tradable credit scheme with $B\ge0$ issued credits and constant charges $g_{i,p}\ge0$, so that $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Recall that $(x,\lambda)$ is a market equilibrium if
--   $$
--   \lambda\ge0,\qquad x\in\mathrm{WE}(\lambda),\qquad G(x)\le B,\qquad \lambda\,(G(x)-B)=0 .
--   $$
--   Then a flow $x$ is a market equilibrium flow, i.e. $(x,\lambda)$ is a market equilibrium for some $\lambda$, if and only if $x$ is an optimal solution of the convex program
--   $$
--   \min_{y\in F}\ \Phi(y)\qquad\text{s.t.}\quad G(y)\le B, \tag{P}
--   $$
--   that is, $x\in F$, $G(x)\le B$ and $\Phi(x)\le\Phi(y)$ for every $y\in F$ with $G(y)\le B$.
--
--   This links the tradable-credit application of Section 5.3 with the convex program (P) of Section 4.1 (instantiated with $\Psi=G$ as in the paragraph on constant externalities). It is the classical efficiency property of tradable credit schemes due to Yang and Wang: the market allocates credits so that travelers reach the potential-minimizing flow among all flows that respect the credit cap.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 pp. 4-5 ('Tradable credit schemes'), Section 4.1 pp. 20-21 ('Constant externalities'), Section 5.3 pp. 33-34 (market equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Market equilibria are exactly the optima of (P)** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, pp. 4-5 "Tradable credit schemes",
Section 4.1 "Constant externalities", pp. 20-21, and Section 5.3, pp. 33-34). Let `τ` have a convex
potential `Φ` and let `(B, g)` be a tradable credit scheme with constant charges `g_{i,p} ≥ 0` and
`B ≥ 0`. A flow `x` is a market equilibrium flow, i.e. `(x, λ)` is a market equilibrium for some
price `λ`, if and only if `x` solves `min {Φ(y) : y ∈ F, G(y) ≤ B}`. -/
theorem section_5_3_market_equilibrium_iff_optimal (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hB : 0 ≤ B) (x : N.Flow) :
    (∃ t, N.IsMarketEquilibrium τ g0 B x t) ↔
      (x ∈ N.feasible ∧ N.G1 g0 x ≤ B ∧ ∀ y ∈ N.feasible, N.G1 g0 y ≤ B → Φ x ≤ Φ y) := by sorry

end CarbonPricingTraffic
