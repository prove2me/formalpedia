-- Prove2me | Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
-- name    : CarbonPricingTraffic.lemma_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:30.222042+00:00
-- url     : https://prove2.me/theorems/29ed2df5-3cf0-5a32-b2e4-4eef25e5a440
-- title:
--   Lemma 3.1: Wardrop equilibria are the solutions of the variational inequality
-- statement:
--   Consider the routing model of Section 2. There is a finite set $I$ of commodities, and each commodity $i$ has a finite nonempty set $\mathcal P_i$ of paths and a demand $d_i>0$. Write $P=\{(i,p): i\in I,\ p\in\mathcal P_i\}$. The set of feasible flows is
--   $$
--   F=\Big\{x\in\mathbb R^P_{\ge0}\ :\ \textstyle\sum_{p\in\mathcal P_i}x_{i,p}=d_i\ \text{for all } i\in I\Big\}.
--   $$
--   Let $c:\mathbb R^P\to\mathbb R^P$ be any cost map. A feasible flow $x$ is a Wardrop equilibrium for $c$ if every path carrying flow is a cheapest path of its commodity: $x_{i,p}>0$ implies $c_{i,p}(x)\le c_{i,q}(x)$ for all $q\in\mathcal P_i$.
--
--   **Lemma 3.1.** A feasible flow $x\in F$ is a Wardrop equilibrium with respect to $c$ if and only if it solves the variational inequality
--   $$
--   \langle c(x),\,y-x\rangle=\sum_{(i,p)\in P}c_{i,p}(x)\,(y_{i,p}-x_{i,p})\;\ge\;0\qquad\text{for all } y\in F. \tag{VI}
--   $$
--
--   This characterization (due to Smith) turns equilibrium questions into variational inequalities. Together with Browder's theorem it yields the existence of equilibria for continuous costs, and it is the basic tool behind the uniqueness and implementability results of the paper.
--
--   **Formalization Note.** The cost map is an arbitrary function `N.Flow → N.Flow`; no continuity is needed for the equivalence.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.1, Lemma 3.1 and (VI), p. 10 (citing Smith 1979)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lemma 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 3.1, p. 10; Smith 1979). A feasible flow `x` is a Wardrop equilibrium
with respect to `c` if and only if it solves the variational inequality (VI):
`⟨c(x), y − x⟩ ≥ 0` for all `y ∈ F`. -/
theorem lemma_3_1 (N : Inst) (c : N.Flow → N.Flow) (x : N.Flow) (hx : x ∈ N.feasible) :
    N.IsWardrop c x ↔ ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c x ip * (y ip - x ip) := by sorry

end CarbonPricingTraffic
