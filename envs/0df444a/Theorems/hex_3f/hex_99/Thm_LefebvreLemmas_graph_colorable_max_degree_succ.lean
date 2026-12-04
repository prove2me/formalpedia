-- Prove2me | Theorems.hex_3f.hex_99.Thm_LefebvreLemmas_graph_colorable_max_degree_succ
-- name    : LefebvreLemmas.graph_colorable_max_degree_succ
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:47.158767+00:00
-- url     : https://prove2.me/theorems/3f994261-c7c3-5ab6-8f1b-d2288259cf8c
-- title:
--   Colorable max degree succ
-- statement:
--   **Greedy colouring bound.** Every finite simple graph $G$ with maximum degree $\Delta(G)$ admits a proper colouring with $\Delta(G) + 1$ colours; that is, $\chi(G) \le \Delta(G) + 1$.
--
--   (Colour the vertices one at a time; each vertex has at most $\Delta$ already-coloured neighbours, so one of the $\Delta + 1$ colours is free.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (greedy colouring bound chi(G) <= Delta(G) + 1, found in every graph theory textbook)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Greedy colouring bound.** Every finite simple graph is `(Δ + 1)`-colourable, where `Δ` is its
maximum degree; that is, `χ(G) ≤ Δ(G) + 1`. -/
theorem graph_colorable_max_degree_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  sorry

end LefebvreLemmas
