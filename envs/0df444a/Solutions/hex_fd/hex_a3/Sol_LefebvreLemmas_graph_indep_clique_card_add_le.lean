-- Prove2me | solution 1 for LefebvreLemmas.graph_indep_clique_card_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:50:58.450218+00:00
-- url     : https://prove2.me/submissions/914a9e70-b02c-4bd7-81b7-6853191fab4b

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S K : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hK : G.IsClique (K : Set V)) :
    (S ∩ K).card ≤ 1 ∧ S.card + K.card ≤ Fintype.card V + 1 := by
  classical
  have hb : (S ∩ K).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨huS, huK⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvS, hvK⟩ := Finset.mem_inter.mp hv
    by_contra hn
    exact hS huS hvS hn (hK huK hvK hn)
  have he := Finset.card_union_add_card_inter S K
  have hl := Finset.card_le_univ (S ∪ K)
  exact ⟨hb, by omega⟩
