-- Prove2me | Theorems.hex_44.hex_31.Thm_LefebvreLemmas_graph_two_vertices_same_degree
-- name    : LefebvreLemmas.graph_two_vertices_same_degree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:43.684611+00:00
-- url     : https://prove2.me/theorems/4431cf9c-95b3-515b-a436-99bfbb597b02
-- title:
--   Two vertices same degree
-- statement:
--   Let $G$ be a finite simple graph on a vertex set $V$ with $|V| \ge 2$. Then there exist two distinct vertices $u \neq v$ with $\deg_G(u) = \deg_G(v)$.
--
--   (The $n = |V|$ degrees lie in $\{0, 1, \dots, n-1\}$; if they were pairwise distinct, both $0$ and $n-1$ would occur, but a vertex of degree $n-1$ is adjacent to the vertex of degree $0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (pigeonhole exercise found in most introductory graph theory texts)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Two vertices of equal degree.** In every finite simple graph with at least two vertices,
some two distinct vertices have the same degree. (Pigeonhole: the `n` degrees lie in
`{0, …, n - 1}`, and `0` and `n - 1` cannot both occur.) -/
theorem graph_two_vertices_same_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
  sorry

end LefebvreLemmas
