-- Prove2me | Theorems.hex_3e.hex_a5.Thm_CarbonPricingTraffic_section_6_relative_gap_excess_flow
-- name    : CarbonPricingTraffic.section_6_relative_gap_excess_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:53.496503+00:00
-- url     : https://prove2.me/theorems/3ea5ccc8-7b9c-5a24-986e-f9d26d11465e
-- title:
--   The Frank–Wolfe gap is the total excess cost; little flow on far-from-shortest paths
-- statement:
--   The computational study (Section 6, p. 35) stops its Frank–Wolfe iterations once the relative gap falls below $0.0001\%$. This theorem explains what the gap measures, in terms of the travellers: it is their total excess cost over shortest paths. Consequently, little flow can sit on markedly suboptimal paths.
--
--   **Setting.** Let $c:\mathbb R^{\mathcal P}\to\mathbb R^{\mathcal P}$ be any cost function (for example the priced cost $c^\lambda=\tau+\lambda g$) and let $x$ be a feasible flow. Write
--   $$\pi_i(x)=\min_{p\in\mathcal P_i}c_{i,p}(x)$$
--   for the shortest-path cost of commodity $i$, and
--   $$\mathrm{gap}(x)=\sum_{(i,p)}c_{i,p}(x)\,x_{i,p}-\sum_i d_i\,\pi_i(x).$$
--   The relative gap is $\mathrm{gap}(x)/\langle c(x),x\rangle$.
--
--   **Statement.**
--
--   1. **Excess-cost identity.**
--   $$\mathrm{gap}(x)=\sum_{(i,p)}x_{i,p}\bigl(c_{i,p}(x)-\pi_i(x)\bigr),$$
--   and every term of this sum is nonnegative.
--   2. **Flow on far-from-shortest paths.** For every $\delta>0$,
--   $$\delta\sum_{(i,p):\ c_{i,p}(x)\ge\pi_i(x)+\delta}x_{i,p}\ \le\ \mathrm{gap}(x).$$
--   3. **Relative gap.** If the relative gap is at most $\varepsilon$, i.e. $\mathrm{gap}(x)\le\varepsilon\,\langle c(x),x\rangle$, then for every $\delta>0$ the amount of flow on paths at least $\delta$ costlier than a shortest path is at most
--   $$\frac{\varepsilon\,\langle c(x),x\rangle}{\delta}.$$
--
--   Thus a flow with relative gap $\varepsilon$ is an approximate Wardrop equilibrium in a transparent sense. The average traveller pays at most a fraction $\varepsilon$ of the average cost above the cheapest alternative, and only a small amount of flow is more than $\delta$ away from it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 (Frank-Wolfe terminated when the relative gap falls below 0.0001%)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The Frank–Wolfe gap as excess cost; flow on far-from-shortest paths** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35:
"terminating Frank–Wolfe when the relative gap falls below 0.0001%"). For a cost function `c` and
a feasible flow `x`, let `π_i(x) = min_{p ∈ P_i} c_{i,p}(x)` be the shortest-path cost of commodity
`i` and `gap(x) = ⟨c(x), x⟩ − ∑_i d_i π_i(x)`. Then
1. `gap(x) = ∑_{(i,p)} x_{i,p} (c_{i,p}(x) − π_i(x))`, the total excess cost of all travellers over
   their shortest paths, each term being nonnegative;
2. for every `δ > 0`, the flow on paths that are at least `δ` costlier than a shortest path is at
   most `gap(x) / δ`: `δ · ∑_{(i,p) : c_{i,p}(x) ≥ π_i(x) + δ} x_{i,p} ≤ gap(x)`;
3. if the relative gap is at most `ε`, i.e. `gap(x) ≤ ε ⟨c(x), x⟩`, then that flow is at most
   `ε ⟨c(x), x⟩ / δ`. -/
theorem section_6_relative_gap_excess_flow (N : Inst) (c : N.Flow → N.Flow) (x : N.Flow)
    (hx : x ∈ N.feasible) :
    let π : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    let gap : ℝ := ∑ ip, c x ip * x ip - ∑ i, N.d i * π i
    gap = ∑ ip, x ip * (c x ip - π ip.1) ∧ (∀ ip, 0 ≤ x ip * (c x ip - π ip.1)) ∧
    (∀ δ : ℝ, 0 < δ →
      δ * ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip ≤ gap) ∧
    ∀ ε δ : ℝ, 0 < δ → gap ≤ ε * ∑ ip, c x ip * x ip →
      ∑ ip ∈ Finset.univ.filter (fun ip => π ip.1 + δ ≤ c x ip), x ip ≤
        ε * (∑ ip, c x ip * x ip) / δ := by sorry

end CarbonPricingTraffic
