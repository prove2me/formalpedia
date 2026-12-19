-- Prove2me | Theorems.hex_02.hex_c2.Thm_CarbonPricingTraffic_section_7_crowded_outside_option
-- name    : CarbonPricingTraffic.section_7_crowded_outside_option
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:01:55.611253+00:00
-- url     : https://prove2.me/theorems/02c2865b-6fac-563e-991a-bfa250bc46a5
-- title:
--   Elastic demand with a crowded outside option: existence, uniqueness, monotone road emissions
-- statement:
--   Section 7 (pp. 39–40) notes that elastic road demand can be modelled by giving each commodity an outside option with a prescribed generalized cost, such as public transport or forgoing the trip. It leaves open the case "when public-transport costs, capacities, crowding, or emissions depend on participation". This theorem treats crowding: the outside option becomes more expensive the more travellers use it. It shows that the structural results for monotone games carry over to this case.
--
--   **Setting.** Every commodity $i$ either uses one of its road paths $p\in\mathcal P_i$ or the outside option $\varnothing$. If $q_i$ denotes the flow of commodity $i$ on the outside option, its cost is $o_i(q_i)$, where each $o_i:\mathbb R\to\mathbb R$ is continuous and nondecreasing. Road paths have travel times $\tau_{i,p}(x)$ depending on the road flow, with $\tau$ continuous and monotone on $\mathbb R^{\mathcal P}_{\ge0}$:
--   $$\sum_{(i,p)}\bigl(\tau_{i,p}(x)-\tau_{i,p}(y)\bigr)(x_{i,p}-y_{i,p})\ge0 .$$
--   The externality classes $j\in J$ have constant road externalities $g_{j,i,p}$, and the outside option causes no externality. A price vector $\lambda\in\mathbb R^J$ adds $\sum_j\lambda_j g_{j,i,p}$ to the cost of road path $p$. Demand $d_i$ is split between road paths and the outside option.
--
--   **Statement.**
--
--   1. The extended cost map (road travel times together with the crowding costs) is monotone on the set of feasible flows.
--   2. For every price vector $\lambda$, the set of Wardrop equilibria is nonempty, convex and compact.
--   3. If $\tau$ is strictly monotone, the Wardrop equilibrium is unique for every price vector. This holds even if the crowding costs $o_i$ are only weakly increasing.
--   4. **Monotonicity of road externalities (Lemma 4.1).** Let $\lambda^1$ and $\lambda^2$ agree outside a class $j$ with $\lambda^1_j<\lambda^2_j$. If $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$, then
--   $$G_j(x^2)\le G_j(x^1),$$
--   where $G_j$ is the total road externality of class $j$.
--
--   So crowding in public transport does not break existence, uniqueness or the monotone response of road emissions to the carbon price. Participation-dependent public-transport costs can therefore be added to the elastic-demand model of Section 7 without losing the guarantees of the paper.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39-40 (elastic demand via an outside option; public-transport costs depending on participation left for future research); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Elastic demand with a crowded outside option** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39–40: elastic road demand via
"an outside option with a prescribed generalized cost" representing public transport; "Characterizing
these games, especially when public-transport costs, capacities, crowding, or emissions depend on
participation … [is] left for future research"). Each commodity `i` may use a road path or the
outside option `none`, whose cost `o_i(q_i)` depends continuously and nondecreasingly on the
participation `q_i` (the flow of commodity `i` on the outside option; crowding). Road paths have
travel times `τ` (continuous and monotone on `ℝ^P_{≥0}`) and constant externalities `g0_j`; the outside
option causes no externality. Then
1. the extended cost is monotone on the feasible set;
2. for every price vector, the set of Wardrop equilibria is nonempty, convex and compact;
3. if `τ` is strictly monotone, the equilibrium is unique for every price vector;
4. raising the price of a single class `j` (others fixed) never increases the total road
   externality `G_j` of class `j` (Lemma 4.1 for this game). -/
theorem section_7_crowded_outside_option (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip})
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (o : N.I → ℝ → ℝ) (ho : ∀ i, Continuous (o i)) (homon : ∀ i, Monotone (o i))
    (g0 : J → N.Path → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    let g' : J → N'.Path → ℝ := fun j ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) 0 (fun p => g0 j ⟨ip.1, p⟩)
    (∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, 0 ≤ ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip)) ∧
    (∀ l : J → ℝ, (N'.WE τ' (Inst.constExt g') l).Nonempty ∧
      Convex ℝ (N'.WE τ' (Inst.constExt g') l) ∧ IsCompact (N'.WE τ' (Inst.constExt g') l)) ∧
    ((∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) →
      ∀ l : J → ℝ, ∃! x, x ∈ N'.WE τ' (Inst.constExt g') l) ∧
    ∀ (l₁ l₂ : J → ℝ) (j : J) (x₁ x₂ : N'.Flow),
      x₁ ∈ N'.WE τ' (Inst.constExt g') l₁ → x₂ ∈ N'.WE τ' (Inst.constExt g') l₂ →
      (∀ k, k ≠ j → l₁ k = l₂ k) → l₁ j < l₂ j →
      Inst.totalExt (Inst.constExt g') j x₂ ≤ Inst.totalExt (Inst.constExt g') j x₁ := by sorry

end CarbonPricingTraffic
