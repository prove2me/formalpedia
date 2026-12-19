-- Prove2me | Theorems.hex_1a.hex_c4.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_path_flow_sharp
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_tolls_path_flow_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:19:49.958132+00:00
-- url     : https://prove2.me/theorems/1ac4607a-9ece-5cfb-8acf-68e81eb7709c
-- title:
--   Heterogeneous users: an optimal path flow that no tolls can enforce
-- statement:
--   For players with heterogeneous toll sensitivities, [tolls enforce the system-optimal edge loads](p2m:theorem/189bd6a0-61a7-588d-a525-3740a1d46a02), but only through *some* path flow with those loads. This theorem shows that the given optimal path flow itself need not be enforceable, so the conclusion of that theorem cannot be strengthened to "every system optimum is a tolled equilibrium".
--
--   **Instance.** The Pigou network has two parallel edges with travel times $t_0(z)=1$ and $t_1(z)=z$. Two commodities with demand $1$ each have toll sensitivities $\alpha_0=1$ and $\alpha_1=2$, and path $p\in\{0,1\}$ of either commodity is edge $p$. Under tolls $\theta$, a player of commodity $i$ on edge $p$ pays $t_p(\ell_p)+\alpha_i\theta_p$.
--
--   **Theorem.**
--
--   1. The flow $x^*$ that sends commodity $0$ on edge $0$ and splits commodity $1$ evenly is feasible and is a system optimum: it minimizes $\ell_0+\ell_1^2$ over all feasible flows, with value $7/4$ and loads $(\ell_0,\ell_1)=(3/2,1/2)$.
--   2. No nonnegative tolls make $x^*$ a Wardrop equilibrium.
--   3. The flow $u$ that splits commodity $0$ evenly and sends commodity $1$ on edge $0$ is feasible, has the same edge loads as $x^*$, and is a Wardrop equilibrium for the tolls $\theta=(0,1/2)$.
--
--   Tolls separate the players by their sensitivity. The less toll-sensitive commodity must take the tolled fast edge, and $x^*$ assigns the roles the wrong way round: it puts the more sensitive commodity on both edges while the less sensitive one stays on the untolled edge.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (edge pricing for heterogeneous players, Cole et al. [11], Fleischer et al. [21], Karakostas and Kolliopoulos [32], Yang and Huang [61]); Section 1, p. 4 ("Road pricing")

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **For heterogeneous users only the optimal loads, not the optimal path flow, can be enforced**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8, edge pricing for players with heterogeneous preferences).
Pigou network with two parallel edges, `t_0(z) = 1` and `t_1(z) = z`, and two commodities with
demand `1` each and toll sensitivities `α_0 = 1`, `α_1 = 2`; path `p` of either commodity uses edge
`p`. The flow `x*` sending commodity `0` on edge `0` and splitting commodity `1` evenly is a system
optimum (total travel time `7/4`), but no nonnegative tolls make `x*` a Wardrop equilibrium.
The flow `u` that splits commodity `0` evenly and sends commodity `1` on edge `0` has the same edge
loads `(3/2, 1/2)` and is a Wardrop equilibrium for the tolls `θ = (0, 1/2)`. -/
theorem section_1_2_heterogeneous_tolls_path_flow_sharp :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let α : N.I → ℝ := fun i => if i = 0 then 1 else 2
    let t : Fin 2 → ℝ → ℝ := fun e z => if e = 0 then 1 else z
    let load : N.Flow → Fin 2 → ℝ := fun x e =>
      ∑ ip ∈ Finset.univ.filter (fun ip : N.Path => (ip.2 : Fin 2) = e), x ip
    let cost : (Fin 2 → ℝ) → N.Flow → N.Flow := fun θ x ip =>
      ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (ip.2 : Fin 2) = e), t e (load x e) +
        α ip.1 * ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (ip.2 : Fin 2) = e), θ e
    let xs : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0) else 1 / 2
    let u : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then 1 / 2 else (if (ip.2 : Fin 2) = 0 then 1 else 0)
    xs ∈ N.feasible ∧
      (∀ x ∈ N.feasible, ∑ e, load xs e * t e (load xs e) ≤ ∑ e, load x e * t e (load x e)) ∧
      ∑ e, load xs e * t e (load xs e) = 7 / 4 ∧
      (¬ ∃ θ : Fin 2 → ℝ, (∀ e, 0 ≤ θ e) ∧ N.IsWardrop (cost θ) xs) ∧
      u ∈ N.feasible ∧ (∀ e, load u e = load xs e) ∧
      N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 2)) u := by sorry

end CarbonPricingTraffic
