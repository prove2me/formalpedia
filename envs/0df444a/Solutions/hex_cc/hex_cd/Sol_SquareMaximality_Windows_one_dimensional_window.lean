-- Prove2me | solution 1 for SquareMaximality.Windows.one_dimensional_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:00.099894+00:00
-- url     : https://prove2.me/submissions/d1e8d261-2fdd-49a2-a8a3-f39f1493dcff

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_2e.hex_3b.Thm_SquareMaximality_Windows_rightBoundaryRun_subset
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
section
set_option autoImplicit false
namespace SquareMaximality
namespace Windows
private theorem card_approachStarts_le (L p a : ℕ) :
    (approachStarts L p a).card ≤ p := by
  have hsub : approachStarts L p a ⊆ Finset.Ico (a - p) a := by
    intro t ht
    simp only [approachStarts, Finset.mem_filter, mem_validWindowStarts] at ht
    simp only [Finset.mem_Ico]
    omega
  calc
    (approachStarts L p a).card ≤ (Finset.Ico (a - p) a).card :=
      Finset.card_le_card hsub
    _ ≤ p := by simp; omega
private theorem rightBoundaryRun_upward {L x y : ℕ} {B : Finset ℕ}
    (hx : x ∈ rightBoundaryRun L B) (hxy : x ≤ y) (hyL : y ≤ L) :
    y ∈ rightBoundaryRun L B := by
  rw [mem_rightBoundaryRun] at hx ⊢
  refine ⟨hyL, ?_⟩
  intro z hz
  apply hx.2
  simp only [Finset.mem_Icc] at hz ⊢
  omega
private theorem card_ordinaryChargedStarts_le (L p : ℕ) (B : Finset ℕ) :
    (ordinaryChargedStarts L p B).card ≤
      (B \ rightBoundaryRun L B).card := by
  apply Finset.card_le_card
  intro t ht
  simp only [ordinaryChargedStarts, Finset.mem_filter] at ht
  exact Finset.mem_sdiff.mpr ht.2
private theorem card_rightChargedStarts_le (L p : ℕ) (B : Finset ℕ) :
    (rightChargedStarts L p B).card ≤ (rightBoundaryRun L B).card := by
  refine Finset.card_le_card_of_injOn (fun t => t + p) ?_ ?_
  · intro t ht
    change t ∈ rightChargedStarts L p B at ht
    simp only [rightChargedStarts, Finset.mem_filter] at ht
    exact ht.2
  · intro t₁ ht₁ t₂ ht₂ h
    exact Nat.add_right_cancel h
private theorem card_internalChargedStarts_le (L p : ℕ) (B : Finset ℕ) :
    (internalChargedStarts L p B).card ≤
      (internalRunStarts L B).card * p := by
  exact Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_approachStarts_le L p a
private theorem meetingWindowStarts_subset_charges (L p : ℕ) (B : Finset ℕ) :
    meetingWindowStarts L p B ⊆
      ordinaryChargedStarts L p B ∪
        (rightChargedStarts L p B ∪ internalChargedStarts L p B) := by
  intro t ht
  rw [mem_meetingWindowStarts] at ht
  rcases ht with ⟨htvalid, b, hbB, htb, hbupper⟩
  by_cases hmeetsRight :
      ∃ x ∈ rightBoundaryRun L B, t ≤ x ∧ x ≤ t + p
  · rcases hmeetsRight with ⟨x, hxright, htx, hxupper⟩
    have hendRight : t + p ∈ rightBoundaryRun L B :=
      rightBoundaryRun_upward hxright hxupper htvalid
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_union.mpr (Or.inl (by
      simp only [rightChargedStarts, Finset.mem_filter, mem_validWindowStarts]
      exact ⟨htvalid, hendRight⟩)))
  · by_cases htB : t ∈ B
    · have htNotRight : t ∉ rightBoundaryRun L B := by
        intro htRight
        exact hmeetsRight ⟨t, htRight, le_rfl, by omega⟩
      apply Finset.mem_union.mpr
      exact Or.inl (by
        simp only [ordinaryChargedStarts, Finset.mem_filter, mem_validWindowStarts]
        exact ⟨htvalid, htB, htNotRight⟩)
    · let S : Finset ℕ := window t p ∩ B
      have hS : S.Nonempty := by
        refine ⟨b, Finset.mem_inter.mpr ⟨?_, hbB⟩⟩
        exact mem_window.mpr ⟨htb, hbupper⟩
      let a : ℕ := S.min' hS
      have haS : a ∈ S := S.min'_mem hS
      have haWin : a ∈ window t p := (Finset.mem_inter.mp haS).1
      have haB : a ∈ B := (Finset.mem_inter.mp haS).2
      have hta : t ≤ a := (mem_window.mp haWin).1
      have haupper : a ≤ t + p := (mem_window.mp haWin).2
      have htaStrict : t < a := by
        have hat : a ≠ t := by
          intro h
          exact htB (h ▸ haB)
        omega
      have haPred : a - 1 ∉ B := by
        intro haPredB
        have haPredWin : a - 1 ∈ window t p := by
          rw [mem_window]
          omega
        have haPredS : a - 1 ∈ S :=
          Finset.mem_inter.mpr ⟨haPredWin, haPredB⟩
        have hmin : a ≤ a - 1 := S.min'_le (a - 1) haPredS
        omega
      have haNotRight : a ∉ rightBoundaryRun L B := by
        intro haRight
        exact hmeetsRight ⟨a, haRight, hta, haupper⟩
      have haInternal : a ∈ internalRunStarts L B := by
        rw [mem_internalRunStarts]
        exact ⟨haupper.trans htvalid, by omega, haB, haPred, haNotRight⟩
      have htApproach : t ∈ approachStarts L p a := by
        simp only [approachStarts, Finset.mem_filter, mem_validWindowStarts]
        exact ⟨htvalid, htaStrict, haupper⟩
      apply Finset.mem_union.mpr
      apply Or.inr
      apply Finset.mem_union.mpr
      apply Or.inr
      exact Finset.mem_biUnion.mpr ⟨a, haInternal, htApproach⟩
end Windows
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution (L p : ℕ) (B : Finset ℕ)
    (_hB : B ⊆ line L) (_hp : p ≤ L) :
    (meetingWindowStarts L p B).card ≤
      B.card + p * (internalRunStarts L B).card := by
  let A := ordinaryChargedStarts L p B
  let R := rightChargedStarts L p B
  let E := internalChargedStarts L p B
  have hcover : meetingWindowStarts L p B ⊆ A ∪ (R ∪ E) := by
    simpa [A, R, E] using meetingWindowStarts_subset_charges L p B
  have hmeeting : (meetingWindowStarts L p B).card ≤ (A ∪ (R ∪ E)).card :=
    Finset.card_le_card hcover
  have hunion : (A ∪ (R ∪ E)).card ≤ A.card + R.card + E.card := by
    calc
      (A ∪ (R ∪ E)).card ≤ A.card + (R ∪ E).card :=
        Finset.card_union_le A (R ∪ E)
      _ ≤ A.card + (R.card + E.card) :=
        Nat.add_le_add_left (Finset.card_union_le R E) A.card
      _ = A.card + R.card + E.card := by omega
  have hA : A.card ≤ (B \ rightBoundaryRun L B).card := by
    simpa [A] using card_ordinaryChargedStarts_le L p B
  have hR : R.card ≤ (rightBoundaryRun L B).card := by
    simpa [R] using card_rightChargedStarts_le L p B
  have hE : E.card ≤ (internalRunStarts L B).card * p := by
    simpa [E] using card_internalChargedStarts_le L p B
  have hpartition :
      (B \ rightBoundaryRun L B).card + (rightBoundaryRun L B).card = B.card :=
    Finset.card_sdiff_add_card_eq_card (rightBoundaryRun_subset L B)
  calc
    (meetingWindowStarts L p B).card ≤ A.card + R.card + E.card :=
      hmeeting.trans hunion
    _ ≤ B.card + (internalRunStarts L B).card * p := by omega
    _ = B.card + p * (internalRunStarts L B).card := by
      rw [Nat.mul_comm]
end SquareMaximality.Windows
