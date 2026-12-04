-- Prove2me | solution 1 for LefebvreLemmas.graph_max_degree_le_edge_colors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:52:19.487427+00:00
-- url     : https://prove2.me/submissions/e2080892-105e-4f75-946b-ee9be784b0dd

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [Fintype α] (c : Sym2 V → α)
    (hc : ∀ u v w, v ≠ w → G.Adj u v → G.Adj u w → c s(u, v) ≠ c s(u, w)) :
    G.maxDegree ≤ Fintype.card α := by
  classical
  apply G.maxDegree_le_of_forall_degree_le
  intro u
  let f : G.neighborSet u → α := fun v => c s(u, v.val)
  have hi : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    by_contra hn
    exact hc u v w hn v.property w.property he
  simpa [G.card_neighborSet_eq_degree] using Fintype.card_le_of_injective f hi
