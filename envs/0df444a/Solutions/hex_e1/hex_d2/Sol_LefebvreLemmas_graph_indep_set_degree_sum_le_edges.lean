-- Prove2me | solution 1 for LefebvreLemmas.graph_indep_set_degree_sum_le_edges
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:05:24.558599+00:00
-- url     : https://prove2.me/submissions/be60cb57-ab45-43db-b987-72849eb5c637

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
  classical
  have hd : (S : Set V).PairwiseDisjoint (fun x => G.incidenceFinset x) := by
    intro u hu v hv hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact hS hu hv hne (G.adj_of_mem_incidenceSet hne ((G.mem_incidenceFinset _ _).mp he) ((G.mem_incidenceFinset _ _).mp hf))
  calc
    ∑ v ∈ S, G.degree v = (S.biUnion (fun x => G.incidenceFinset x)).card := by simp [Finset.card_biUnion hd]
    _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ => G.incidenceFinset_subset v)
