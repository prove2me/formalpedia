-- Prove2me | Theorems.hex_10.hex_76.Thm_CarbonPricingTraffic_section_6_cordon_shortest_path
-- name    : CarbonPricingTraffic.section_6_cordon_shortest_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:52:19.7075+00:00
-- url     : https://prove2.me/theorems/107615ed-31ee-5501-a5e9-9340ab280f87
-- title:
--   Cordon-priced shortest path = min of two ordinary shortest paths
-- statement:
--   In the cordon-pricing experiments (Section 6, p. 35), the externality is path-based: $g_{i,p}=1$ if path $p$ contains an edge of the cordon $C$, and $g_{i,p}=0$ otherwise. This charge is not a sum of edge charges, so a standard shortest-path routine does not apply directly. The source instead uses "an adapted A* search algorithm, compatible with the path-based cordon-pricing formulation". This theorem gives the reduction that makes such an adaptation possible: the cordon-priced shortest path is the better of two ordinary shortest paths.
--
--   **Setting.** Fix a commodity $i$, a flow $x$ and the resulting travel times $\tau_{i,p}(x)$. Let $\lambda\ge0$ be the permit price. The cordon-priced cost of path $p$ is
--   $$c^\lambda_{i,p}=\tau_{i,p}(x)+\lambda\cdot\mathbf 1[p\text{ enters }C].$$
--
--   **Statement.**
--
--   1. **Lower bounds.** A number $v$ satisfies $v\le c^\lambda_{i,p}$ for all paths $p$ if and only if $v\le\tau_{i,p}(x)$ for every path $p$ avoiding $C$ and $v\le\lambda+\tau_{i,p}(x)$ for every path $p$.
--   2. **Two shortest-path problems.** If some path of commodity $i$ avoids $C$, then
--   $$\min_{p}c^\lambda_{i,p}=\min\Bigl\{\lambda+\min_{p}\tau_{i,p}(x),\ \min_{p\text{ avoids }C}\tau_{i,p}(x)\Bigr\}.$$
--   3. **Captive commodities.** If every path of commodity $i$ enters $C$, then
--   $$\min_{p}c^\lambda_{i,p}=\lambda+\min_{p}\tau_{i,p}(x).$$
--
--   So the cheapest cordon-priced path is found by two ordinary shortest-path computations: one in the whole network and one in the network with the cordon edges removed. As a function of $\lambda$, the shortest cordon-priced cost has slope $1$ up to the threshold $\min_{p\text{ avoids }C}\tau_{i,p}-\min_p\tau_{i,p}$ and is constant afterwards. Beyond that threshold, no further price increase changes what commodity $i$ pays.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 (path-based cordon externality g_{i,p}=1 iff p contains an edge in C; adapted A* search for the path-based cordon-pricing formulation)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Shortest paths under path-based cordon pricing** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: cordon pricing is
"modelled with path-based externality values by setting `g_{i,p} := 1`, if `p` contains an edge in
`C`, and `g_{i,p} := 0`, otherwise", and "an adapted A* search algorithm, compatible with the
path-based cordon-pricing formulation" solves the shortest-path subproblems). Let `hit (i,p)` say
that path `p` of commodity `i` enters the cordon, `λ ≥ 0` the permit price, and fix travel times
`τ(x)`. The cordon-priced cost of path `p` is `τ_{i,p}(x) + λ · 1[hit (i,p)]`. Then
1. (lower bounds) a value `v` is at most every cordon-priced path cost iff `v` is at most the travel
   time of every path avoiding the cordon and at most `λ` plus the travel time of every path;
2. (two shortest-path problems) if some path of commodity `i` avoids the cordon, the cordon-priced
   shortest-path cost equals `min(λ + min_p τ_{i,p}(x), min_{p avoids C} τ_{i,p}(x))`;
3. if no path of commodity `i` avoids the cordon, it equals `λ + min_p τ_{i,p}(x)`. -/
theorem section_6_cordon_shortest_path (N : Inst) (hit : N.Path → Prop) [DecidablePred hit]
    (τ : N.Flow → N.Flow) (x : N.Flow) (i : N.I) (lam : ℝ) (hlam : 0 ≤ lam) :
    let cost : N.P i → ℝ := fun p => τ x ⟨i, p⟩ + lam * (if hit ⟨i, p⟩ then 1 else 0)
    (∀ v : ℝ, (∀ q, v ≤ cost q) ↔
      (∀ q, ¬hit ⟨i, q⟩ → v ≤ τ x ⟨i, q⟩) ∧ ∀ q, v ≤ lam + τ x ⟨i, q⟩) ∧
    (∀ hne : (Finset.univ.filter (fun q : N.P i => ¬hit ⟨i, q⟩)).Nonempty,
      Finset.univ.inf' Finset.univ_nonempty cost =
        min (lam + Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩))
          ((Finset.univ.filter (fun q : N.P i => ¬hit ⟨i, q⟩)).inf' hne
            (fun q : N.P i => τ x ⟨i, q⟩))) ∧
    ((∀ q, hit ⟨i, q⟩) →
      Finset.univ.inf' Finset.univ_nonempty cost =
        lam + Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩)) := by sorry

end CarbonPricingTraffic
