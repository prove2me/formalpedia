-- Prove2me | Theorems.hex_3b.hex_b1.Thm_LefebvreLemmas_graph_edges_le_sum_degree_vertex_cover
-- name    : LefebvreLemmas.graph_edges_le_sum_degree_vertex_cover
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:44.981483+00:00
-- url     : https://prove2.me/theorems/3bb1749b-6ae7-50d2-9121-d3a77228aec7
-- title:
--   Edges le sum degree vertex cover
-- statement:
--   Let $G$ be a finite simple graph and $C \subseteq V(G)$ a vertex cover (every edge has an endpoint in $C$). Then $|E(G)| \le \sum_{v \in C} \deg(v)$. In particular $|E(G)| \le \tau(G)\,\Delta(G)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (union bound over the edges incident to the cover)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Edges are covered by the degrees of a vertex cover.** If every edge of a finite simple graph
has an endpoint in `C`, then `|E(G)| ≤ ∑_{v ∈ C} deg v`; in particular `|E(G)| ≤ τ(G) · Δ(G)`. -/
theorem graph_edges_le_sum_degree_vertex_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) :
    G.edgeFinset.card ≤ ∑ v ∈ C, G.degree v := by
  sorry

end LefebvreLemmas
