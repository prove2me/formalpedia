-- Prove2me | Theorems.hex_30.hex_12.Thm_CarbonPricingTraffic_section_1_2_side_constrained_equilibrium
-- name    : CarbonPricingTraffic.section_1_2_side_constrained_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:07:22.232862+00:00
-- url     : https://prove2.me/theorems/30124602-a532-59dd-a70c-7b6ccb5cb5f3
-- title:
--   Side-constrained traffic equilibria are Wardrop equilibria with complementary capacity tolls
-- statement:
--   Section 1.2 (p. 8) cites Larsson and Patriksson's side-constrained traffic equilibrium models, in which edge capacities are imposed as hard constraints on the flow. This theorem gives their central decentralization result in the model of the paper. Side-constrained equilibria are exactly the ordinary Wardrop equilibria under nonnegative edge tolls that are charged only on saturated edges. In applications these tolls are interpreted as queueing delays.
--
--   **Setting.** Let $E$ be a finite set of edges with capacities $C_e\in\mathbb R$, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a flow $z$ is $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. The path travel times $\tau$ are arbitrary: they may be nonseparable, non-monotone and discontinuous.
--
--   **Statement.** For a flow $x$, the following are equivalent.
--
--   1. **Wardrop equilibrium with complementary tolls.** There are edge tolls $\theta_e\ge0$ such that
--       - $x$ is a Wardrop equilibrium for the tolled costs $\tau_{i,p}(x)+\sum_{e\in p}\theta_e$;
--       - every capacity is respected, $x_e\le C_e$;
--       - tolls are charged only on saturated edges,
--   $$\theta_e\,(x_e-C_e)=0\qquad\text{for all }e\in E .$$
--   2. **Side-constrained equilibrium.** $x$ is feasible, $x_e\le C_e$ for all $e$, and
--   $$\langle\tau(x),x\rangle\le\langle\tau(x),y\rangle\qquad\text{for every feasible }y\text{ with }y_e\le C_e\text{ for all }e .$$
--
--   Capacity constraints are thus a special case of the externality budgets of the paper. Each edge is its own externality class, with constant externality $\mathbf 1[e\in p]$ and budget $C_e$, and the capacity tolls are the corresponding market-clearing prices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: Larsson and Patriksson [37], side constrained traffic equilibrium models; proof via Section 5.3, pp. 33-34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Side-constrained traffic equilibria are tolled Wardrop equilibria** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8, citing
Larsson and Patriksson, "Side constrained traffic equilibrium models"; proof via the
market-equilibrium characterization of Section 5.3, pp. 33–34). Let `E` be a finite set of edges with
capacities `C_e`, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, `x_e` the load of edge
`e`, and `τ` arbitrary path travel times. For a flow `x`, the following are equivalent:
1. there are edge tolls `θ_e ≥ 0` such that `x` is a Wardrop equilibrium for the tolled costs
   `τ_{i,p}(x) + ∑_{e ∈ p} θ_e`, every capacity is respected (`x_e ≤ C_e`), and `θ_e (x_e − C_e) = 0`
   (tolls only on saturated edges);
2. `x` is a side-constrained equilibrium: `x` is feasible, respects all capacities, and
   `⟨τ(x), x⟩ ≤ ⟨τ(x), y⟩` for every feasible `y` respecting all capacities. -/
theorem section_1_2_side_constrained_equilibrium (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (C : E → ℝ) (x : N.Flow) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x ∧
        (∀ e, load x e ≤ C e) ∧ ∀ e, θ e * (load x e - C e) = 0) ↔
      (x ∈ N.feasible ∧ (∀ e, load x e ≤ C e) ∧
        ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by sorry

end CarbonPricingTraffic
