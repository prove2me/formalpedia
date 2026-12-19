-- Prove2me | solution 1 for Erdos617.accounting
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.86574+00:00
-- url     : https://prove2.me/submissions/93ce9bee-8baf-4b11-98bd-728403d8bd3c

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools
import Theorems.hex_98.hex_c1.Thm_Erdos617_P_split

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

/-- Summing the minimum degree over the neighbourhood. -/
lemma mindeg_sum {v : V} {W : Finset V} {d : ℕ} (hv : v ∈ W) (hmin : ∀ x ∈ W, d ≤ dg G x W) :
    dg G v W * d ≤ dg G v W + P G (nb G v W) + cr G (nb G v W) (nn G v W) := by
  have : ∑ x ∈ nb G v W, d ≤ ∑ x ∈ nb G v W,
      (1 + dg G x (nb G v W) + dg G x (nn G v W)) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← dg_split hv hx]; exact hmin x (nb_subset v W hx)
  rw [Finset.sum_const, smul_eq_mul, card_nb, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_nb] at this
  unfold P cr; simpa using this

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + 2 * dg G v W + dg G v W * (dg G v W - 1) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := P_le (G := G) (nb G v W)
  rw [card_nb] at h2
  rw [P_split (G := G) hv]
  set d := dg G v W
  have : d * d = d + d * (d - 1) := by
    rcases d with _ | d
    · simp
    · simp; ring
  omega
