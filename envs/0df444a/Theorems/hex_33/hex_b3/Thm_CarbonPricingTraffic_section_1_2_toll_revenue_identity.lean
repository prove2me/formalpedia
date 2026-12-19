-- Prove2me | Theorems.hex_33.hex_b3.Thm_CarbonPricingTraffic_section_1_2_toll_revenue_identity
-- name    : CarbonPricingTraffic.section_1_2_toll_revenue_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:02:54.058651+00:00
-- url     : https://prove2.me/theorems/33b3b33c-555a-5ab0-9c87-1b3f326c6b24
-- title:
--   Toll revenue identity: revenue = users' equilibrium cost minus travel time
-- statement:
--   This identity underlies the minimization of total toll revenue over the polyhedron of enforcing tolls (Dial, cited in Section 1.2).
--
--   Let $E$ be a finite set of edges and let each commodity–path pair $(i,p)$ use some of the edges. Let $\tau$ be any path cost function, $\theta\in\mathbb R^E$ an edge toll vector, and $u$ a feasible flow that is a Wardrop equilibrium of the tolled costs
--   $$c_{i,p}=\tau_{i,p}(u)+\sum_{e\in p}\theta_e .$$
--   Let $\pi_i=\min_{p}c_{i,p}$ be the equilibrium cost of commodity $i$, and $u_e=\sum_{(i,p):\,e\in p}u_{i,p}$ the load of $u$ on edge $e$. Then the total toll revenue is
--   $$\sum_{e\in E}\theta_e\,u_e=\sum_{i}d_i\,\pi_i-\sum_{(i,p)}\tau_{i,p}(u)\,u_{i,p}.$$
--
--   The last sum is the total travel time of $u$, which does not depend on $\theta$. So among all toll vectors enforcing the same flow $u$, the revenue and the users' total equilibrium cost $\sum_id_i\pi_i$ differ by a constant. Minimizing the tolls collected is the same as minimizing what users pay in total, travel time plus tolls.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (toll polyhedron of Bergendorff et al., Hearn and Ramana, Larsson and Patriksson; Dial [18, 19]: minimization of the total tolls collected)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Toll revenue identity** (for the toll polyhedron of Bergendorff et al., Hearn and Ramana, and
Larsson and Patriksson, and Dial's minimization of the total tolls collected, as cited in Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8). Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity
`i` uses `e`, `τ` any path cost function and `θ` an edge toll vector under which the feasible flow
`u` is a Wardrop equilibrium of the tolled costs `c_{i,p} = τ_{i,p}(u) + ∑_{e ∈ p} θ_e`. Let
`π_i = min_p c_{i,p}` be the equilibrium (tolled) cost of commodity `i`. Then the total toll revenue
satisfies
`∑_e θ_e u_e = ∑_i d_i π_i − ∑_{(i,p)} τ_{i,p}(u) u_{i,p}`,
where `u_e` is the load of `u` on `e`. In particular, among toll vectors enforcing `u`, minimizing
the revenue is the same as minimizing the users' total equilibrium cost `∑_i d_i π_i`. -/
theorem section_1_2_toll_revenue_identity (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (u : N.Flow) (θ : E → ℝ)
    (hθ : N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) :
    ∑ e, θ e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => τ u ⟨i, p⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, p⟩), θ e) -
        ∑ ip, τ u ip * u ip := by sorry

end CarbonPricingTraffic
