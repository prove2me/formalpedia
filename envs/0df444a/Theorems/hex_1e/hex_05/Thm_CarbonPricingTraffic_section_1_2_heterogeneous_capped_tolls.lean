-- Prove2me | Theorems.hex_1e.hex_05.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_capped_tolls
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_capped_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:26:11.18889+00:00
-- url     : https://prove2.me/theorems/1e05879a-26f9-5c4c-9f0c-1b59fcf75b16
-- title:
--   Capped tolls for heterogeneous users: an exact-penalty characterization
-- statement:
--   This theorem combines two variants of edge pricing that Section 1.2 of the paper cites: players with **heterogeneous** preferences between travel time and money (Cole et al., Fleischer et al., Karakostas and Kolliopoulos, Yang and Huang), and tolls with an **edge-dependent upper bound** (Bonifaci et al., Jelinek et al.).
--
--   Let $E$ be a finite edge set. Commodity $i$ has toll sensitivity $\alpha_i>0$, and edge $e$ has toll cap $\kappa_e\ge0$. Under tolls $\theta$, a player of commodity $i$ on path $p$ incurs
--   $$
--   \tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e ,
--   $$
--   where the travel times $\tau$ may be nonseparable. Write $\ell_e(x)=\sum_{(i,p):\,e\in p}x_{i,p}$ for the physical load of edge $e$.
--
--   **Theorem.** A feasible flow $u$ is a Wardrop equilibrium for some tolls with $0\le\theta_e\le\kappa_e$ ($e\in E$) if and only if, for every feasible flow $x$,
--   $$
--   \sum_{i,p}\frac{\tau_{i,p}(u)}{\alpha_i}\,u_{i,p}\;\le\;\sum_{i,p}\frac{\tau_{i,p}(u)}{\alpha_i}\,x_{i,p}+\sum_{e\in E}\kappa_e\max\bigl\{0,\ \ell_e(x)-\ell_e(u)\bigr\}.
--   $$
--
--   Two special cases:
--
--   - As the caps grow, the penalty becomes the hard constraint $\ell(x)\le\ell(u)$, which is the [characterization for heterogeneous users](p2m:theorem/2ca23d33-21e2-5b52-9c99-c5d1db46f81f).
--   - For homogeneous users ($\alpha\equiv1$), it is the [capped road-toll characterization](p2m:theorem/0786e256-62f8-540a-b0a9-1624d6426928).
--
--   The proof divides each commodity's costs by $\alpha_i$ and applies the [capped-price version of Theorem 3.1](p2m:theorem/49469b8e-b705-5994-ad39-824240997eba).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (heterogeneous players: Cole et al. [11], Fleischer et al. [21], Karakostas and Kolliopoulos [32], Yang and Huang [61]; toll upper bounds: Bonifaci et al. [7], Jelinek et al. [30]); via Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Capped tolls for heterogeneous users** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: edge pricing for players with
heterogeneous preferences (Cole et al., Fleischer et al., Karakostas and Kolliopoulos, Yang and
Huang) combined with an edge-dependent upper bound on the toll (Bonifaci et al., Jelinek et al.);
via Theorem 3.1, p. 10). Commodity `i` has toll sensitivity `α_i > 0` and edge `e` has toll cap
`κ_e ≥ 0`. A feasible flow `u` is a Wardrop equilibrium for `τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e` with
some tolls `0 ≤ θ_e ≤ κ_e` if and only if, for every feasible `x`,
`∑ (τ_{i,p}(u)/α_i) u_{i,p} ≤ ∑ (τ_{i,p}(u)/α_i) x_{i,p} + ∑_e κ_e max(0, ℓ_e(x) - ℓ_e(u))`, where
`ℓ_e` is the (unweighted) edge load. -/
theorem section_1_2_heterogeneous_capped_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (κ : E → ℝ) (hκ : ∀ e, 0 ≤ κ e) (τ : N.Flow → N.Flow) (u : N.Flow)
    (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e ∧ θ e ≤ κ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip +
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) := by sorry

end CarbonPricingTraffic
