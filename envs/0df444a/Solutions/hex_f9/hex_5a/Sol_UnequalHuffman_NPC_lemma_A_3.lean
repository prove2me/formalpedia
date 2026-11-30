-- Prove2me | solution 1 for UnequalHuffman.NPC.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:43:37.527341+00:00
-- url     : https://prove2.me/submissions/06fb3690-568b-4f90-a73d-0eed8b430e0c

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

private def w0 : Fin (checkData.length + 1) → State := ![{(-3), 0}, {(-2), 0}, {(-1), 0}, 0]

private theorem h0 : ∀ Y ∈ paths true checkData ({(-3), 0} : State), Y = w0 := by decide

private def w1 : Fin (checkData.length + 1) → State := ![{(-3), 1}, {(-2), 1}, {(-1), 1}, 0]

private theorem h1 : ∀ Y ∈ paths true checkData ({(-3), 1} : State), Y = w1 := by decide

private def w2 : Fin (checkData.length + 1) → State := ![{(-2), 0}, {(-1), 0}, {0, 0}, 0]

private theorem h2 : ∀ Y ∈ paths true checkData ({(-2), 0} : State), Y = w2 := by decide

private theorem noPath : paths true checkData ({(-2), 1} : State) = 0 := by decide

open LeafData

/-- Lemma A.3 (p. 41), for the three-level edge-check construction of its proof (`checkData`):
for `a, b ∈ {0, 1}`, a sequence from `{-3 + a, b}` with the prescribed leaf counts and intervals
exists iff `(a, b) ≠ (1, 1)`; for each permitted input it is unique, ends with no internal
vertices, and has score zero. -/
theorem solution (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((∃ X : Fin (checkData.length + 1) → Multiset ℤ, checkData.IsFeasibleSeq {-3 + a, b} X) ↔
      ¬ (a = 1 ∧ b = 1)) ∧
    (¬ (a = 1 ∧ b = 1) →
      ∃ X : Fin (checkData.length + 1) → Multiset ℤ,
        checkData.IsFeasibleSeq {-3 + a, b} X ∧ X (Fin.last _) = 0 ∧ checkData.score X = 0 ∧
        ∀ Y : Fin (checkData.length + 1) → Multiset ℤ,
          checkData.IsFeasibleSeq {-3 + a, b} Y → Y = X) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hw : checkData.IsFeasibleSeq {(-3), 0} w0 := by simp only [LeafData.IsFeasibleSeq, LeafData.SatisfiesIntervals, LeafData.levelLeaves, sort_eq_sorted]; decide
    constructor
    · exact ⟨fun _ => by decide, fun _ => ⟨w0, hw⟩⟩
    · intro _
      refine ⟨w0, hw, by decide, ?_, fun Y hy => h0 Y (of_feasible hy)⟩
      simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]
      decide
  · have hw : checkData.IsFeasibleSeq {(-3), 1} w1 := by simp only [LeafData.IsFeasibleSeq, LeafData.SatisfiesIntervals, LeafData.levelLeaves, sort_eq_sorted]; decide
    constructor
    · exact ⟨fun _ => by decide, fun _ => ⟨w1, hw⟩⟩
    · intro _
      refine ⟨w1, hw, by decide, ?_, fun Y hy => h1 Y (of_feasible hy)⟩
      simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]
      decide
  · have hw : checkData.IsFeasibleSeq {(-2), 0} w2 := by simp only [LeafData.IsFeasibleSeq, LeafData.SatisfiesIntervals, LeafData.levelLeaves, sort_eq_sorted]; decide
    constructor
    · exact ⟨fun _ => by decide, fun _ => ⟨w2, hw⟩⟩
    · intro _
      refine ⟨w2, hw, by decide, ?_, fun Y hy => h2 Y (of_feasible hy)⟩
      simp only [LeafData.score, LeafData.levelLeaves, sort_eq_sorted]
      decide
  · constructor
    · constructor
      · rintro ⟨X, h⟩
        have hh := of_feasible h
        rw [show -3 + (1:ℤ) = -2 by decide, noPath] at hh
        exact (Multiset.notMem_zero X hh).elim
      · exact fun h => (h ⟨rfl, rfl⟩).elim
    · exact fun h => (h ⟨rfl,rfl⟩).elim
