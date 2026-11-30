-- Prove2me | Theorems.hex_19.hex_4d.Thm_DirectedGlobalMincut_Sampling_exponentially_many_min_rooted_cuts
-- name    : DirectedGlobalMincut.Sampling.exponentially_many_min_rooted_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:58.082132+00:00
-- url     : https://prove2.me/theorems/194d665c-1b8e-4700-ad53-1888f3c83312
-- title:
--   A digraph on $n$ vertices can have $2^{n-2}$ rooted minimum cuts
-- statement:
--   Directed graphs can have exponentially many rooted minimum cuts.
--
--   For every $k\ge0$ there is a directed graph $G$ on $n=k+2$ vertices with root $0$ and unit arc weights in which
--
--   1. every rooted cut (nonempty $S$, $0\notin S$) is entered by at least one arc, so the rooted minimum cut value is $1$; and
--   2. at least $2^k=2^{n-2}$ rooted cuts are entered by exactly one arc, i.e. are rooted minimum cuts.
--
--   The example has an arc $0\to1$ and arcs $1\to j$ for $j=2,\dots,k+1$. Every set $\{1\}\cup A$ with $A\subseteq\{2,\dots,k+1\}$ is entered only by $0\to1$.
--
--   In undirected graphs the number of minimum cuts is at most $\binom n2$, which tree-packing approaches to minimum cut rely on. In the directed setting the minimum is not unique even up to polynomial multiplicity. This is why the algorithm of the source finds one rooted minimum cut by sampling a tree that $1$-respects some fixed minimum cut $S^*$ and then recovering a cut with flows (Theorem 2.1), instead of enumerating all near-minimum cuts.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 1-2 (rooted minimum cuts, Theorem 2.1 recovers one rooted minimum cut); this example shows a directed graph can have exponentially many rooted minimum cuts, in contrast with the O(n^2) bound for undirected minimum cuts (Karger); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem exponentially_many_min_rooted_cuts (k : ℕ) :
    ∃ G : DirectedGlobalMincut.Sampling.Graph (k + 2) (k + 1),
      (∀ S, IsRootedCut 0 S → 1 ≤ (G.enteringArcs S).card) ∧
      2 ^ k ≤ (Finset.univ.filter (fun S : Finset (Fin (k + 2)) =>
        IsRootedCut 0 S ∧ (G.enteringArcs S).card = 1)).card := by sorry

end DirectedGlobalMincut.Sampling
