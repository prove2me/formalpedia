-- Prove2me | Theorems.hex_07.hex_86.Thm_CarbonPricingTraffic_section_1_2_capped_road_tolls
-- name    : CarbonPricingTraffic.section_1_2_capped_road_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:04:35.371258+00:00
-- url     : https://prove2.me/theorems/0786e256-62f8-540a-b0a9-1624d6426928
-- title:
--   Road tolls with edge-dependent upper bounds: an exact-penalty characterization
-- statement:
--   This theorem specializes the [capped-price implementability theorem](p2m:theorem/49469b8e-b705-5994-ad39-824240997eba) to the paper's road-pricing application (Section 1, p. 4: $J=E$ and $g_{i,p,e}\equiv\alpha_i$ for $e\in p$). The result is the toll problem with an edge-dependent upper bound on every toll, which Section 1.2 attributes to Bonifaci et al. and Jelinek et al.
--
--   Let $E$ be a finite edge set and let commodity $i$ have time–money trade-off $\alpha_i$. Each edge $e$ has a toll cap $\kappa_e\ge0$. Under tolls $\theta\in\mathbb R^E$, a player of commodity $i$ on path $p$ incurs the cost
--   $$
--   \tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e .
--   $$
--   Write $\ell^\alpha_e(x)=\sum_{(i,p):\,e\in p}\alpha_i\,x_{i,p}$ for the $\alpha$-weighted load of edge $e$. For a feasible flow $u$, the following are equivalent:
--
--   1. there are tolls with $0\le\theta_e\le\kappa_e$ for all $e$ such that $u$ is a Wardrop equilibrium;
--   2. for every feasible flow $x$,
--   $$
--   \sum_{i,p}\tau_{i,p}(u)\,u_{i,p}\;\le\;\sum_{i,p}\tau_{i,p}(u)\,x_{i,p}+\sum_{e\in E}\kappa_e\max\bigl\{0,\ \ell^\alpha_e(x)-\ell^\alpha_e(u)\bigr\}.
--   $$
--
--   Setting $\kappa_e=0$ for $e\notin T$ and letting $\kappa_e$ grow on $T$ recovers road pricing with bounded support. With unbounded caps on all edges it recovers the LP characterization of enforceable flows of Cole et al., Fleischer et al., Karakostas–Kolliopoulos and Yang–Huang.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Road pricing") and Section 1.2, p. 8 (edge-dependent upper bounds on tolls, Bonifaci et al. [7], Jelinek et al. [30]); via Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Road tolls with edge-dependent upper bounds** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Road pricing", in the
setting with an edge-dependent upper bound `κ_e` on the toll considered by Bonifaci et al. and
Jelinek et al., Section 1.2, p. 8). Let `uses (i,p) e` say that path `p` of commodity `i` uses edge
`e`, `α_i` the time–money trade-off of commodity `i` and `κ_e ≥ 0` the toll cap of edge `e`. A
feasible flow `u` is a Wardrop equilibrium for `τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e` with some tolls
`0 ≤ θ_e ≤ κ_e` if and only if, for every feasible `x`,
`∑ τ(u) u ≤ ∑ τ(u) x + ∑_e κ_e · max(0, ℓ^α_e(x) - ℓ^α_e(u))`, where `ℓ^α_e(x)` is the
`α`-weighted load of edge `e`. -/
theorem section_1_2_capped_road_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ) (κ : E → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e ∧ θ e ≤ κ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip +
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) := by sorry

end CarbonPricingTraffic
