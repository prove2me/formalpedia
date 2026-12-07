-- Prove2me | Theorems.hex_34.hex_6d.Thm_QCircuitGrowth_footnote_1
-- name    : QCircuitGrowth.footnote_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:15.36113+00:00
-- url     : https://prove2.me/theorems/346d7cdc-e030-5d38-a626-c824e6adca41
-- title:
--   Footnote 1 — $X\,\overline{Y}\subseteq\overline{XY}$ in a topological group
-- statement:
--   Let $G$ be a topological group and $X,Y\subseteq G$ arbitrary subsets. Then
--
--   $$X\,\overline{Y}\subseteq\overline{XY},$$
--
--   where $XY=\{xy : x\in X,\ y\in Y\}$ and the bar is the closure.
--
--   The paper uses this inclusion in Eq. (4) to show that once $U^B(k_0+1)$ lies in the Zariski closure of $U^B(k_0)$, all later $U^B(k)$ do too.
--
--   Differences from the source: none.
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Footnote 1, p. 1

import Mathlib

open Pointwise

namespace QCircuitGrowth

/-- Footnote 1 (arXiv:2205.05668v1, p. 1). For all subsets `X, Y` of a topological group,
`X · closure(Y) ⊆ closure(X Y)`. -/
theorem footnote_1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X Y : Set G) : X * closure Y ⊆ closure (X * Y) := by sorry

end QCircuitGrowth
