-- Prove2me | Theorems.hex_31.hex_b6.Thm_LefebvreLemmas_graph_connected_of_many_edges
-- name    : LefebvreLemmas.graph_connected_of_many_edges
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:47.177936+00:00
-- url     : https://prove2.me/theorems/31b6a46c-63a1-524e-81ae-ec8e9baaf7d2
-- title:
--   Connected of many edges
-- statement:
--   Let $G$ be a simple graph on $n \ge 1$ vertices with $|E(G)| > \binom{n-1}{2}$. Then $G$ is connected; moreover any two distinct vertices are adjacent or have a common neighbour (diameter at most $2$).
--
--   The bound is sharp: $K_{n-1}$ together with an isolated vertex has $\binom{n-1}{2}$ edges and is disconnected.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (standard exercise; the counting goes through deg(u)+deg(v) >= n-1 for any two vertices)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Many edges force connectivity.** A simple graph on `n ≥ 1` vertices with more than
`binom(n - 1, 2)` edges is connected, and in fact any two distinct vertices are adjacent or have a
common neighbour. The bound is sharp: `K_{n-1}` plus an isolated vertex. -/
theorem graph_connected_of_many_edges {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : (Fintype.card V - 1).choose 2 < G.edgeFinset.card) :
    G.Connected ∧ ∀ u v : V, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  sorry

end LefebvreLemmas
