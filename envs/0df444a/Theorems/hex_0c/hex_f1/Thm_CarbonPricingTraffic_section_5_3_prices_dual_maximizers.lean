-- Prove2me | Theorems.hex_0c.hex_f1.Thm_CarbonPricingTraffic_section_5_3_prices_dual_maximizers
-- name    : CarbonPricingTraffic.section_5_3_prices_dual_maximizers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:45.167581+00:00
-- url     : https://prove2.me/theorems/0cf1ddcf-cdfa-5e89-bfa9-b17b3edc0e81
-- title:
--   Tradable credits: market equilibrium prices = maximizers of the dual $v(\lambda)-\lambda B$
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and let $(B,g)$ be a feasible tradable credit scheme with $B\ge0$ credits and constant charges $g_{i,p}\ge0$. Define the value function and the dual function
--   $$
--   v(\lambda)=\inf_{y\in F}\bigl(\Phi(y)+\lambda G(y)\bigr),\qquad d(\lambda)=v(\lambda)-\lambda B\qquad(\lambda\ge0).
--   $$
--   Then a price $\lambda\ge0$ is a market equilibrium price, i.e. some $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le B$ and $\lambda(G(x)-B)=0$, if and only if
--   $$
--   d(\lambda)=\max_{\mu\ge0}d(\mu).
--   $$
--
--   So the market equilibrium prices are exactly the optimal Lagrange multipliers of the capped program $\min\{\Phi(y):y\in F,\ G(y)\le B\}$. Since $d$ is concave, its set of maximizers is a closed interval. This gives a duality explanation of Lemma 5.6, which identifies the price set as $[\underline\lambda,\overline\lambda]$.
-- source:
--   Duality view of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6, Section 5.3, p. 34, together with Section 4.1 (KKT multipliers of (P))

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Market equilibrium prices are the maximizers of the dual function** (duality view of
Lemma 5.6 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 5.3, p. 34). Let `τ` have a convex potential `Φ`, and let `(B, g)` be a
feasible tradable credit scheme with constant charges `g_{i,p} ≥ 0` and `B ≥ 0`. With
`v(λ) = inf_{y ∈ F} Φ(y) + λ G(y)`, a price `λ ≥ 0` is a market equilibrium price if and only if it
maximizes the dual function `d(λ) = v(λ) - λ B` over `λ ≥ 0`. -/
theorem section_5_3_prices_dual_maximizers (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    let v : ℝ → ℝ := fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible)
    ∀ t, 0 ≤ t → (N.IsMarketEqPrice τ g0 B t ↔ ∀ s, 0 ≤ s → v s - s * B ≤ v t - t * B) := by sorry

end CarbonPricingTraffic
