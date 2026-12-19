-- Prove2me | solution 1 for Erdos617.cover_two_alpha2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:28.764531+00:00
-- url     : https://prove2.me/submissions/b5744ba3-82f9-47a9-8262-642fb6116e0b

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {S A : Finset V} {b c : V} (hAS : A ⊆ S) (hb : b ∈ S) (hc : c ∈ S)
    (hbA : b ∉ A) (hcA : c ∉ A) (hbc : b ≠ c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G S 2) :
    A.card ≤ dg G b A + dg G c A := by
  have hcov : A ⊆ A.filter (G.Adj b) ∪ A.filter (G.Adj c) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have n1 := h1 ha; have n2 := h2 ha
    have hI : Indep G {b, c, a} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nbc | exact n1 | exact n2
        | exact fun h => nbc h.symm | exact fun h => n1 h.symm | exact fun h => n2 h.symm
    have hsub : ({b, c, a} : Finset V) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hb
      · exact hc
      · exact hAS ha
    have := hα _ hsub hI
    have hba : b ≠ a := fun h => hbA (h ▸ ha)
    have hca : c ≠ a := fun h => hcA (h ▸ ha)
    rw [Finset.card_insert_of_notMem (by simp [hbc, hba]),
      Finset.card_insert_of_notMem (by simp [hca]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (A.filter (G.Adj b)) (A.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega
