-- Prove2me | solution 1 for BinaryTreeAutomata.Automaton.weighted_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:26:14.094353+00:00
-- url     : https://prove2.me/submissions/fab51002-a603-4af9-b40b-917950969604

import Mathlib
import Definitions.hex_f1.hex_1f.Def_BinaryTreeAutomata_Optimum
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
import Theorems.hex_74.hex_71.Thm_BinaryTreeAutomata_Automaton_weightedTotal_eq

namespace BinaryTreeAutomata
namespace Optimum

private theorem hom_sum {α : Type} (S : Finset α) (v : α → ℕ) (c : ℤ) (hs : S.Nonempty) :
    (∑ z ∈ S, value c 1 (v z)) = value c S.card (S.sup v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    by_cases h : s.Nonempty
    · rw [Finset.sum_insert hx, ih h, Finset.card_insert_of_notMem hx, Finset.sup_insert]
      change choose (.value c 1 (v x)) (.value c s.card (s.sup v)) = _
      simp [choose,Nat.add_comm]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp

private theorem absorb_sum {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ) (n k : ℕ)
    (h : ∀ z ∈ S, c < w z) :
    value c n k + (∑ z ∈ S, value (w z) 1 (v z)) = value c n k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,← add_assoc]
    have hc := h x (by simp)
    have hm : value c n k + value (w x) 1 (v x) = value c n k := by
      change choose _ _ = _
      simp [choose,hc]
    rw [hm]
    exact ih (fun z hz => h z (by simp [hz]))

/-- A finite nonempty family with known minimum cost has exactly its true optimum multiplicity
and the largest secondary key of a minimizing witness. -/
theorem sum_minimizers {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ)
    (lower : ∀ z ∈ S, c ≤ w z) (hit : ∃ z ∈ S, w z = c) :
    (∑ z ∈ S, value (w z) 1 (v z)) =
      value c (S.filter (fun z => w z = c)).card ((S.filter (fun z => w z = c)).sup v) := by
  classical
  let W := S.filter (fun z => w z = c)
  have hn : W.Nonempty := by
    obtain ⟨z,hz,he⟩ := hit
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  have he : (∑ z ∈ W, value (w z) 1 (v z)) = value c W.card (W.sup v) := by
    rw [← hom_sum W v c hn]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => w z = c), he]
  apply absorb_sum
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
  exact lt_of_le_of_ne (lower z hz) (Ne.symm hn)

end Optimum

namespace Term

variable {L B : Type}

theorem marking_optimum (w : L → Bool → ℤ × ℕ) (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun a b => Optimum.value (w a b).1 1 (w a b).2) z =
      Optimum.value (t.scores w z).1 1 (t.scores w z).2 := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    simp only [markingWeight,il,ir,scores]
    change Optimum.value (_+_) (1*1) (_+_) = _
    rfl

end Term

namespace Automaton

/-- The same tables compute the optimum and its exact multiplicity for signed costs.
The last field can select an optimal witness when markings carry distinct secondary keys. -/
theorem certified_weighted_optimum {L B : Type} (A : Automaton (L × Bool) B)
    (w : L → Bool → ℤ × ℕ) (t : Term L B) (c : ℤ)
    (lower : ∀ z : t.Marking, A.accept (A.eval (t.marked z)) = true → c ≤ (t.scores w z).1)
    (hit : ∃ z : t.Marking, A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c) :
    let best := Finset.univ.filter (fun z : t.Marking =>
      A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c)
    A.weightedTotal (fun a b => Optimum.value (w a b).1 1 (w a b).2) t =
      Optimum.value c best.card (best.sup fun z => (t.scores w z).2) := by
  classical
  dsimp only
  rw [weightedTotal_eq]
  simp_rw [Term.marking_optimum]
  let valid := Finset.univ.filter (fun z : t.Marking => A.accept (A.eval (t.marked z)) = true)
  have h := Optimum.sum_minimizers valid (fun z => (t.scores w z).1) (fun z => (t.scores w z).2) c
    (fun z hz => lower z (Finset.mem_filter.mp hz).2) (by simpa [valid] using hit)
  rw [← Finset.sum_filter]
  simpa [valid,Finset.filter_filter] using h

end Automaton
end BinaryTreeAutomata

open BinaryTreeAutomata.Automaton
open BinaryTreeAutomata

theorem solution {L B : Type} (A : Automaton (L × Bool) B)
    (w : L → Bool → ℤ × ℕ) (t : Term L B) (c : ℤ)
    (lower : ∀ z : t.Marking, A.accept (A.eval (t.marked z)) = true → c ≤ (t.scores w z).1)
    (hit : ∃ z : t.Marking, A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c) :
    let best := Finset.univ.filter (fun z : t.Marking =>
      A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c)
    A.weightedTotal (fun a b => Optimum.value (w a b).1 1 (w a b).2) t =
      Optimum.value c best.card (best.sup fun z => (t.scores w z).2) := by
  apply BinaryTreeAutomata.Automaton.certified_weighted_optimum <;> assumption
