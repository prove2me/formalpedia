-- Prove2me | solution 1 for LefebvreLemmas.graph_common_neighbor_of_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:06:55.829858+00:00
-- url     : https://prove2.me/submissions/daf7babb-f374-40f4-966e-738c2b0f80b3

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  classical
  by_contra hno
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hu hv
    exact hno ⟨w, (G.mem_neighborFinset _ _).mp hu, ((G.mem_neighborFinset _ _).mp hv).symm⟩
  have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ ({u, v} : Finset V)ᶜ := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have ha := (G.mem_neighborFinset _ _).mp hw
      have hn : w ≠ v := fun he => hadj (he ▸ ha)
      simp [ha.ne.symm, hn]
    · have ha := (G.mem_neighborFinset _ _).mp hw
      have hn : w ≠ u := fun he => hadj (he ▸ ha.symm)
      simp [ha.ne.symm, hn]
  have hb := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_compl, Finset.card_pair huv] at hb
  have hp := Finset.card_le_univ ({u, v} : Finset V)
  rw [Finset.card_pair huv] at hp
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hb
  omega
