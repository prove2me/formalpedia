-- Prove2me | Theorems.hex_0f.hex_05.Thm_LefebvreLemmas_graph_bipartite_degree_double_count
-- name    : LefebvreLemmas.graph_bipartite_degree_double_count
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:45.710759+00:00
-- url     : https://prove2.me/theorems/0f05ca6a-ed50-54d0-a51f-e92b69978a7f
-- title:
--   Bipartite degree double count
-- statement:
--   Let $G$ be a bipartite graph with parts $S$ and $T$ (finite, every edge joins $S$ to $T$), with finite neighbourhoods. If $\deg(v) \ge a$ for all $v \in S$ and $\deg(w) \le b$ for all $w \in T$, then $a\,|S| \le b\,|T|$.
--
--   In particular, if $G$ is $k$-regular with $k \ge 1$, then $|S| = |T|$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (double counting of edges between the two parts)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Double counting in a bipartite graph.** Let `G` be bipartite with parts `s` and `t`. If every
vertex of `s` has degree at least `a` and every vertex of `t` has degree at most `b`, then
`a |s| ≤ b |t|`. In particular a `k`-regular bipartite graph with `k ≥ 1` has parts of equal size. -/
theorem graph_bipartite_degree_double_count {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {s t : Finset V} (h : G.IsBipartiteWith ↑s ↑t) {a b : ℕ}
    (hs : ∀ v ∈ s, a ≤ G.degree v) (ht : ∀ w ∈ t, G.degree w ≤ b) :
    a * s.card ≤ b * t.card ∧ (∀ k, 0 < k → G.IsRegularOfDegree k → s.card = t.card) := by
  sorry

end LefebvreLemmas
