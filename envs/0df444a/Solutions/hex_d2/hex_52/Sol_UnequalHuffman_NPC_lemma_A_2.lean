-- Prove2me | solution 1 for UnequalHuffman.NPC.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:43:35.53271+00:00
-- url     : https://prove2.me/submissions/03400049-5fa2-432c-8339-7eb0c4f34d2f

import Definitions.hex_e8.hex_d2.Def_UnequalHuffman_NPC_Gadgets

namespace UnequalHuffman.NPC
namespace GadgetCheck

abbrev Row := List (ℤ × ℤ × ℤ)
abbrev State := Multiset ℤ

/-- Insertion sort is convenient for kernel evaluation of these short integer lists. -/
def sorted (s : State) : List ℤ :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) fun a b h => by
    rw [← List.mergeSort_eq_insertionSort (· ≤ ·), ← List.mergeSort_eq_insertionSort (· ≤ ·)]
    exact congrArg (fun x : State => x.sort) (Quot.sound h)

theorem sort_eq_sorted (s : State) : s.sort = sorted s := by
  refine Quot.inductionOn s fun l => ?_
  exact List.mergeSort_eq_insertionSort (· ≤ ·) l

def fits (r : Row) (s t : State) : Prop :=
  List.Forall₂ (fun (p : ℤ × ℤ × ℤ) (z : ℤ) => p.1 ≤ z ∧ z ≤ p.2.1) r (sorted (E s - t))

instance (r : Row) (s t : State) : Decidable (fits r s t) := by unfold fits; infer_instance

private def next (r : Row) (s : State) : Multiset State :=
  if r.length = 0 then {E s} else if (E s).card = r.length then {0}
  else ((E s).powersetCard ((E s).card - r.length)).dedup

private theorem mem_next {r : Row} {x y : State} (h : y ≤ E x)
    (hc : (E x - y).card = r.length) : y ∈ next r x := by
  have he := Multiset.card_le_card h
  rw [Multiset.card_sub h] at hc
  unfold next
  split_ifs with hn hn
  · simp only [Multiset.mem_singleton]
    apply Multiset.eq_of_le_of_card_le h
    omega
  · simp only [Multiset.mem_singleton, ← Multiset.card_eq_zero]
    omega
  · exact Multiset.mem_dedup.mpr (Multiset.mem_powersetCard.mpr ⟨h, by omega⟩)

/-- Enumerate the paths of the transition system, pruning solely on prescribed constraints. -/
def paths (tight : Bool) : (D : LeafData) → State → Multiset (Fin (D.length + 1) → State)
  | [], x => {fun _ => x}
  | r :: rs, x => ((next r x).filter fun y => tight = false ∨ fits r x y).bind
      (fun y => (paths tight rs y).map (Fin.cons x))

private theorem paths_complete (tight : Bool) (D : LeafData) (s : State)
    (X : Fin (D.length + 1) → State) (h : D.IsSeq s X)
    (hi : tight = true → D.SatisfiesIntervals X) : X ∈ paths tight D s := by
  induction D generalizing s with
  | nil =>
    simp only [paths, Multiset.mem_singleton]
    funext i
    have hi : i.val < 1 := i.isLt
    have hz : i = 0 := Fin.ext (show i.val = 0 by omega)
    exact hz ▸ h.1
  | cons r rs ih =>
    obtain ⟨rfl, ht⟩ := h
    have hn := ht 0
    have hy : X 1 ∈ next r (X 0) := mem_next hn.1 hn.2
    have hy' : tight = false ∨ fits r (X 0) (X 1) := by
      cases tight with
      | false => exact Or.inl rfl
      | true =>
        right
        unfold fits
        rw [← sort_eq_sorted]
        exact hi rfl 0
    apply Multiset.mem_bind.mpr
    refine ⟨X 1, Multiset.mem_filter.mpr ⟨hy, hy'⟩, Multiset.mem_map.mpr ?_⟩
    refine ⟨fun i => X i.succ, ih (X 1) (fun i => X i.succ) ⟨rfl, fun j => ht j.succ⟩
      (fun hh j => hi hh j.succ), ?_⟩
    exact Fin.cons_self_tail X

theorem of_seq {D : LeafData} {s : State} {X : Fin (D.length + 1) → State}
    (h : D.IsSeq s X) : X ∈ paths false D s := paths_complete false D s X h (by simp)

theorem of_feasible {D : LeafData} {s : State} {X : Fin (D.length + 1) → State}
    (h : D.IsFeasibleSeq s X) : X ∈ paths true D s := paths_complete true D s X h.1 (fun _ => h.2)

instance (D : LeafData) (x : State) (X : Fin (D.length + 1) → State) : Decidable (D.IsSeq x X) := by
  unfold LeafData.IsSeq; infer_instance
instance (D : LeafData) (X : Fin (D.length + 1) → State) : Decidable (D.SatisfiesIntervals X) := by
  unfold LeafData.SatisfiesIntervals; infer_instance
instance (D : LeafData) (x : State) (X : Fin (D.length + 1) → State) : Decidable (D.IsFeasibleSeq x X) := by
  unfold LeafData.IsFeasibleSeq; infer_instance

end GadgetCheck
end UnequalHuffman.NPC

open UnequalHuffman.NPC UnequalHuffman.NPC.GadgetCheck

set_option maxRecDepth 40000

set_option maxHeartbeats 8000000

private def w0 : Fin (copyData.length + 1) → State := ![{0}, {0, 1}, {0, 1, 1, 2}, {0, 1, 1, 1, 2, 2, 2, 3}, {0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4}, {0, 5}, {1, 5}]

private theorem h0 : ∀ Y ∈ paths false copyData ({0} : State), Y ≠ w0 → -5 ≤ copyData.score Y := by simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]; decide

private def w1 : Fin (copyData.length + 1) → State := ![{1}, {1, 2}, {1, 2, 2, 3}, {1, 2, 2, 2, 3, 3, 3, 4}, {1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5}, {1, 6}, {2, 6}]

private theorem h1 : ∀ Y ∈ paths false copyData ({1} : State), Y ≠ w1 → -5 ≤ copyData.score Y := by simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]; decide

open LeafData

/-- Lemma A.2 (p. 41), for the six-level Copy construction of its proof (`copyData`): for
`b ∈ {0, 1}`, all its leaf intervals have width one, and there is a sequence of coordinate
multisets from `{b}` with the prescribed leaf counts that ends in `{1 + b, 5 + b}`, has score
`-6` and satisfies the leaf intervals, while every other sequence from `{b}` with the prescribed
leaf counts (intervals not required, final multiset unrestricted) has score at least `-5`. -/
theorem solution (b : ℤ) (hb : b = 0 ∨ b = 1) :
    (∀ lvl ∈ copyData, ∀ p ∈ lvl, p.2.1 - p.1 = 1) ∧
    ∃ X : Fin (copyData.length + 1) → Multiset ℤ,
      copyData.IsSeq {b} X ∧ X (Fin.last _) = {1 + b, 5 + b} ∧ copyData.score X = -6 ∧
      copyData.SatisfiesIntervals X ∧
      ∀ Y : Fin (copyData.length + 1) → Multiset ℤ, copyData.IsSeq {b} Y → Y ≠ X →
        -5 ≤ copyData.score Y := by
  rcases hb with rfl | rfl
  · refine ⟨by decide, w0, by decide, by decide, ?_, ?_, fun Y hy => h0 Y (of_seq hy)⟩
    · simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]
      decide
    · simp only [LeafData.SatisfiesIntervals, LeafData.levelLeaves, sort_eq_sorted]
      decide
  · refine ⟨by decide, w1, by decide, by decide, ?_, ?_, fun Y hy => h1 Y (of_seq hy)⟩
    · simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]
      decide
    · simp only [LeafData.SatisfiesIntervals, LeafData.levelLeaves, sort_eq_sorted]
      decide
