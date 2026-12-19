-- Prove2me | Theorems.hex_3e.hex_44.Thm_CarbonPricingTraffic_section_1_2_side_constrained_existence
-- name    : CarbonPricingTraffic.section_1_2_side_constrained_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:08:22.869643+00:00
-- url     : https://prove2.me/theorems/3e440717-48b2-5f21-abbd-55b790680867
-- title:
--   Existence of side-constrained equilibria with complementary capacity tolls
-- statement:
--   This is the existence counterpart of the characterization of side-constrained traffic equilibria (Larsson and Patriksson, cited in Section 1.2, p. 8). Whenever the edge capacities can be met at all and travel times are continuous, there is a capacity-respecting equilibrium supported by nonnegative edge tolls on saturated edges.
--
--   **Setting.** Let $E$ be a finite set of edges with capacities $C_e$, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a flow $z$ is $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. The path travel times $\tau$ are continuous on the set $F$ of feasible flows and otherwise arbitrary: they may be nonseparable, non-monotone, and have no potential.
--
--   **Statement.** Suppose some feasible flow respects all capacities. Then there are edge tolls $\theta_e\ge0$ and a feasible flow $x$ such that:
--
--   1. $x$ is a Wardrop equilibrium for the tolled costs $\tau_{i,p}(x)+\sum_{e\in p}\theta_e$;
--   2. $x_e\le C_e$ for every edge, and
--   $$\theta_e\,(x_e-C_e)=0\qquad\text{for all }e\in E,$$
--   so only saturated edges carry a toll;
--   3. $x$ is a side-constrained equilibrium:
--   $$\langle\tau(x),x\rangle\le\langle\tau(x),y\rangle\qquad\text{for every feasible }y\text{ with }y_e\le C_e\text{ for all }e .$$
--
--   The tolls can be read as the queueing delays that arise at bottlenecks operating at capacity. The theorem is the edge-capacity instance of the existence of market equilibria of tradable credit schemes for continuous travel times and constant externalities. That existence result in turn rests on Theorem 3.2 and Kakutani's fixed-point theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: Larsson and Patriksson [37]; proof via market equilibrium existence (Section 5.3) and Theorem 3.2, p. 11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of side-constrained equilibria and capacity tolls** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8, citing Larsson
and Patriksson, "Side constrained traffic equilibrium models"; proof via the existence of market
equilibria, Section 5.3, and Theorem 3.2, p. 11). Let `E` be a finite set of edges with capacities
`C_e`, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, and `x_e` the load of edge `e`. If
the travel times `τ` are continuous on the feasible set and some feasible flow respects all
capacities, then there are edge tolls `θ_e ≥ 0` and a flow `x` such that
1. `x` is a Wardrop equilibrium for the tolled costs `τ_{i,p}(x) + ∑_{e ∈ p} θ_e`;
2. `x_e ≤ C_e` for every edge, and `θ_e (x_e − C_e) = 0` (tolls only on saturated edges);
3. `x` is a side-constrained equilibrium: `⟨τ(x), x⟩ ≤ ⟨τ(x), y⟩` for every feasible `y` respecting
   all capacities. -/
theorem section_1_2_side_constrained_existence (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (C : E → ℝ) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∃ y ∈ N.feasible, ∀ e, load y e ≤ C e) →
    ∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧ ∃ x : N.Flow,
      N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x ∧
      (∀ e, load x e ≤ C e) ∧ (∀ e, θ e * (load x e - C e) = 0) ∧
      ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip := by sorry

end CarbonPricingTraffic
