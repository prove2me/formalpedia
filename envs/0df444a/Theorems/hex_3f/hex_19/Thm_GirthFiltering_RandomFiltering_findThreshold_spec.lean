-- Prove2me | Theorems.hex_3f.hex_19.Thm_GirthFiltering_RandomFiltering_findThreshold_spec
-- name    : GirthFiltering.RandomFiltering.findThreshold_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:27.795798+00:00
-- url     : https://prove2.me/theorems/3f198922-ed64-438d-9451-5fc0954d4c97
-- title:
--   Algorithm 2 computes the critical threshold in linear time
-- statement:
--   For every list multigraph $L$ of $m$ labelled records, the three-way median recursion `findThreshold` of Algorithm 2 returns exactly the largest cycle bottleneck
--   $$\tau(L)=\sup_{C\text{ cycle of }L}\ \min_{e\in C}X(e)\qquad(\tau(L)=-\infty\text{ for a forest}),$$
--   for every label tape, including tapes with tied labels. Its charged cost is at most $C(m+1)$ for one absolute constant $C>0$, and it is cost-additive.
--
--   This is the linear-time implementation of SampleThreshold: each round either keeps the records above the median, returns the median, or contracts the forest at or above the median and recurses on the records below it.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, Algorithm 2 FindThreshold (p. 5) and the analysis on p. 4

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem findThreshold_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ L : List ActiveEdge,
      CostAdditive (findThreshold L) ∧
      (runCharged (findThreshold L)).1 = listThreshold L ∧
      ((runCharged (findThreshold L)).2 : ℝ) ≤ C * (L.length + 1 : ℕ) := by sorry

end GirthFiltering.RandomFiltering
