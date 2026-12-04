-- Prove2me | Theorems.hex_0f.hex_35.Thm_LefebvreLemmas_graph_edges_add_edges_compl
-- name    : LefebvreLemmas.graph_edges_add_edges_compl
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:47.159965+00:00
-- url     : https://prove2.me/theorems/0f35106c-b042-58b4-aefb-8fa2b72c6f66
-- title:
--   Edges add edges compl
-- statement:
--   For every finite simple graph $G$ on $n$ vertices with complement $\overline{G}$,
--   $$|E(G)| + |E(\overline{G})| = \binom{n}{2}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (every pair of distinct vertices is an edge of exactly one of G and its complement)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Edges of a graph and of its complement.** For a finite simple graph on `n` vertices,
`|E(G)| + |E(Gᶜ)| = binom(n, 2)`. -/
theorem graph_edges_add_edges_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  sorry

end LefebvreLemmas
