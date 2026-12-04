-- Prove2me | solution 1 for LefebvreLemmas.graph_exists_degree_ge_average
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:50:54.36683+00:00
-- url     : https://prove2.me/submissions/f53a3549-c53c-4dca-b7b2-4f1a5b122746

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ v, 2 * G.edgeFinset.card ≤ Fintype.card V * G.degree v) ∧
      ∃ w, Fintype.card V * G.degree w ≤ 2 * G.edgeFinset.card := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  rw [← G.sum_degrees_eq_twice_card_edges]
  constructor
  · refine ⟨v, ?_⟩
    simpa [← hv] using (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => G.degree_le_maxDegree x))
  · refine ⟨w, ?_⟩
    simpa [← hw] using (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => G.minDegree_le_degree x))
