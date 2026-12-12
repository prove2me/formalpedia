-- Prove2me | Theorems.hex_46.hex_30.Thm_OpenProblems_QEDE179_claim
-- name    : OpenProblems.QEDE179.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:46:45.754811+00:00
-- url     : https://prove2.me/theorems/4630e7d2-8c3f-4ae6-bf0d-073c207ec70d
-- title:
--   Randomized query complexity of monotone graph properties beyond n^{4/3}
-- statement:
--   For n-vertex graph properties f that are invariant under vertex relabelling, monotone increasing and nontrivial (the empty graph lacks f, the complete graph has f), let R(f) be the bounded-error randomized decision-tree complexity: the least d such that a probability distribution over deterministic decision trees of depth at most d, each query asking whether a pair {i,j} is an edge, outputs f(G) with probability at least 2/3 for every graph G. Prove there exist $\varepsilon>0$ and $c>0$ such that $R(f)\ge c\,n^{4/3+\varepsilon}$ for every $n$ and every such $f$.
-- source:
--   QED open problem QED-E179, https://floration.github.io/QED/#QED-E179

import Mathlib
import Definitions.hex_c3.hex_12.Def_QED_E179

namespace OpenProblems.QEDE179
theorem claim : Claim := by sorry
end OpenProblems.QEDE179
