-- Prove2me | solution 1 for LefebvreLemmas.graph_bipartite_four_mul_edges_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:53:20.571786+00:00
-- url     : https://prove2.me/submissions/048185e2-af22-44ee-b455-14911795a651

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : Finset V} (h : G.IsBipartiteWith ↑s ↑t) :
    G.edgeFinset.card ≤ s.card * t.card ∧ 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  classical
  have h₁ : G.edgeFinset.card ≤ s.card * t.card := by
    rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges h]
    simpa using Finset.sum_le_sum (fun v hv => SimpleGraph.isBipartiteWith_degree_le h hv)
  have hd : Disjoint s t := Finset.disjoint_coe.mp h.disjoint
  have hn := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint hd] at hn
  have hp := Nat.pow_le_pow_left hn 2
  exact ⟨h₁, by nlinarith [four_mul_le_sq_add s.card t.card]⟩
