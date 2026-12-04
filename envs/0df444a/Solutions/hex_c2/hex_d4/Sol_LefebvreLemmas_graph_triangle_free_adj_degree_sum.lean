-- Prove2me | solution 1 for LefebvreLemmas.graph_triangle_free_adj_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:58:13.435484+00:00
-- url     : https://prove2.me/submissions/afe9d59b-5234-47e6-867e-7199465b000a

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  classical
  have hi := SimpleGraph.isIndepSet_neighborSet_of_triangleFree (G := G) hG u
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have hvw := (G.mem_neighborFinset v w).mp hw'
    exact hi huv ((G.mem_neighborFinset u w).mp hw) hvw.ne hvw
  simpa [Finset.card_union_of_disjoint hd] using Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
