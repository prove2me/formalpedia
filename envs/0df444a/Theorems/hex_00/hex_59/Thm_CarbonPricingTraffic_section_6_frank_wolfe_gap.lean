-- Prove2me | Theorems.hex_00.hex_59.Thm_CarbonPricingTraffic_section_6_frank_wolfe_gap
-- name    : CarbonPricingTraffic.section_6_frank_wolfe_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:41.690303+00:00
-- url     : https://prove2.me/theorems/0059ae4f-598e-5ad7-be57-e80d45a3c0c3
-- title:
--   The Frank–Wolfe gap certifies Wardrop equilibria
-- statement:
--   Let $c:\mathbb R^P\to\mathbb R^P$ be a path cost function, for example the priced cost $c^\lambda=\tau+\sum_j\lambda_jg_j$, and let $x$ be a feasible flow. The **Frank–Wolfe gap** of $x$ is
--   $$\operatorname{gap}(x)=\langle c(x),x\rangle-\sum_{i\in I}d_i\min_{p\in P_i}c_{i,p}(x).$$
--   It is the current cost minus the cost of routing all demand on currently cheapest paths. Then:
--
--   1. $\langle c(x),x-y\rangle\le\operatorname{gap}(x)$ for every feasible flow $y$, with equality when $y$ is an all-or-nothing flow that routes each $d_i$ on a cheapest path of commodity $i$; thus $\operatorname{gap}(x)=\max_{y\in F}\langle c(x),x-y\rangle$ is the value of the linearized Frank–Wolfe subproblem;
--   2. $\operatorname{gap}(x)\ge0$;
--   3. $\operatorname{gap}(x)=0$ if and only if $x$ is a Wardrop equilibrium with respect to $c$;
--   4. if $c$ has a convex potential $\Phi$ (Definition 4.1), then
--   $$\Phi(x)-\min_{y\in F}\Phi(y)\le\operatorname{gap}(x).$$
--
--   This justifies the stopping rule of the computational study in Section 6: the equilibria for price $\lambda$ are the minimizers of the BMW potential (Proposition 4.1), and the Frank–Wolfe gap certifies how far an iterate is from this minimum. Each evaluation of the gap needs one shortest-path computation per commodity.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 (Frank–Wolfe minimization of the BMW potential, terminated by the relative gap); Lemma 3.1 (p. 10) and Proposition 4.1 (p. 18)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The Frank–Wolfe gap as a stopping criterion** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: "determine an approximate
minimum of the BMW potential using a simple Frank–Wolfe type algorithm … terminating Frank–Wolfe when
the relative gap falls below 0.0001%"). For a cost function `c` (e.g. the priced cost `c^λ`) and a
feasible flow `x`, let `gap(x) = ⟨c(x), x⟩ − ∑_i d_i · min_{p ∈ P_i} c_{i,p}(x)`. Then:
1. `⟨c(x), x − y⟩ ≤ gap(x)` for every feasible `y`, with equality for an all-or-nothing flow `y` on
   cheapest paths (the linearized Frank–Wolfe subproblem);
2. `gap(x) ≥ 0`;
3. `gap(x) = 0` if and only if `x` is a Wardrop equilibrium for `c` (Lemma 3.1);
4. if `c` has a convex potential `Φ` (Definition 4.1), then `Φ(x) − Φ(y) ≤ gap(x)` for every
   feasible `y`: the gap bounds the suboptimality of `x` for the potential. -/
theorem section_6_frank_wolfe_gap (N : Inst) (c : N.Flow → N.Flow) (x : N.Flow)
    (hx : x ∈ N.feasible) :
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    (∀ y ∈ N.feasible, ∑ ip, c x ip * (x ip - y ip) ≤ gap) ∧
    (∃ y ∈ N.feasible, ∑ ip, c x ip * (x ip - y ip) = gap) ∧
    0 ≤ gap ∧
    (gap = 0 ↔ N.IsWardrop c x) ∧
    ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ c → ∀ y ∈ N.feasible, Φ x - Φ y ≤ gap := by sorry

end CarbonPricingTraffic
