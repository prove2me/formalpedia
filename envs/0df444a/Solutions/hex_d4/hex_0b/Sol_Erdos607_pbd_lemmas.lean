-- Prove2me | solution 1 for Erdos607.pbd_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:25:52.016041+00:00
-- url     : https://prove2.me/submissions/d2588f5b-219f-4a8b-ac70-dab4f2c39578

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
public import Theorems.hex_49.hex_42.Thm_Erdos607_collinearSym2
public import Theorems.hex_44.hex_2b.Thm_Erdos607_collinearCyclic
public import Theorems.hex_83.hex_a7.Thm_Erdos607_line_eq

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (P : Finset (ℝ × ℝ)) :
    (∀ B ∈ blocks P, 2 ≤ B.card) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (∃! B, B ∈ blocks P ∧ x ∈ B ∧ y ∈ B)) := by
  constructor
  · intro B hB
    have hB' : B ∈ (Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p))).filter (fun B => 2 ≤ B.card) := by
      simpa [blocks] using hB
    exact (Finset.mem_filter.mp hB').2
  · intro x hx y hy hxy
    -- Existence witness: collinearSet P x y
    have hxx : collinear x y x := by simp [collinear]
    have hyy : collinear x y y := by simp [collinear]; ac_rfl
    have hxin : x ∈ collinearSet P x y := by
      rw [collinearSet, mem_filter]
      exact ⟨hx, hxx⟩
    have hyin : y ∈ collinearSet P x y := by
      rw [collinearSet, mem_filter]
      exact ⟨hy, hyy⟩
    have hcard2 : 2 ≤ (collinearSet P x y).card := by
      have hsub : ({x, y} : Finset (ℝ × ℝ)) ⊆ collinearSet P x y := by
        intro z hz
        simp at hz
        rcases hz with (rfl | rfl)
        · exact hxin
        · exact hyin
      have h1 : ({x, y} : Finset (ℝ × ℝ)).card ≤ (collinearSet P x y).card :=
        Finset.card_le_card hsub
      have h2 : ({x, y} : Finset (ℝ × ℝ)).card = 2 := by
        simp [hxy]
      linarith
    have hinBi : collinearSet P x y ∈
        Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p)) := by
      rw [Finset.mem_biUnion]
      refine ⟨x, hx, ?_⟩
      rw [Finset.mem_image]
      refine ⟨y, ?_, rfl⟩
      rw [mem_erase]
      exact ⟨Ne.symm hxy, hy⟩
    have hcanon : collinearSet P x y ∈ blocks P := by
      rw [blocks, mem_filter]
      exact ⟨hinBi, hcard2⟩
    -- Uniqueness: any block B containing x and y equals collinearSet P x y
    refine ⟨collinearSet P x y, ⟨hcanon, ⟨hxin, hyin⟩⟩, fun B hB => ?_⟩
    obtain ⟨hBmem, hxyB⟩ := hB
    have hBf : B ∈ Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p)) := by
      rw [blocks] at hBmem
      exact (Finset.mem_filter.mp hBmem).1
    rcases (Finset.mem_biUnion.mp hBf) with ⟨p, hp, hBim⟩
    rcases (Finset.mem_image.mp hBim) with ⟨q, hinq, rfl⟩
    have hcollx : collinear p q x := by
      have : x ∈ collinearSet P p q := hxyB.1
      rw [collinearSet, Finset.mem_filter] at this
      exact this.2
    have hcolly : collinear p q y := by
      have : y ∈ collinearSet P p q := hxyB.2
      rw [collinearSet, Finset.mem_filter] at this
      exact this.2
    have hpq : p ≠ q := by
      intro heq
      rw [heq] at hinq
      exact (Finset.notMem_erase q P) hinq
    ext z
    by_cases hpex : x = p
    · -- Case 1: x = p (so y ≠ p)
      have hyneq : y ≠ p := by
        intro hy; subst hy
        subst hpex
        tauto
      have hle2 := line_eq p q y hpq hyneq hcolly
      simp only [collinearSet, mem_filter] at ⊢
      constructor
      · intro hz
        have h1 : collinear p q z := hz.2
        have h2 : collinear p y z := (hle2 z).mp h1
        have h3 : collinear x y z := by simpa [hpex] using h2
        exact ⟨hz.1, h3⟩
      · intro hz
        have h1 : collinear x y z := hz.2
        have h2 : collinear p y z := by simpa [← hpex] using h1
        have h3 : collinear p q z := (hle2 z).mpr h2
        exact ⟨hz.1, h3⟩
    · -- Case 2: x ≠ p
      have hpx : p ≠ x := Ne.symm hpex
      have hcolxy : collinear x y p := by
        have h1 := line_eq p q x hpq hpex hcollx
        have h2 : collinear p x y := (h1 y).mp hcolly
        exact (collinearCyclic p x y).mp h2
      have hle_xy_p := line_eq x y p hxy hpx hcolxy
      simp only [collinearSet, mem_filter] at ⊢
      constructor
      · intro hz
        have h1 : collinear p q z := hz.2
        have h2 : collinear p x z := (line_eq p q x hpq hpex hcollx z).mp h1
        have h3 : collinear x p z := (collinearSym2 x p z).mpr h2
        exact ⟨hz.1, (hle_xy_p z).mpr h3⟩
      · intro hz
        have h1 : collinear x y z := hz.2
        have h2 : collinear x p z := (hle_xy_p z).mp h1
        have h3 : collinear p x z := (collinearSym2 x p z).mp h2
        have h4 : collinear p q z := (line_eq p q x hpq hpex hcollx z).mpr h3
        exact ⟨hz.1, h4⟩
end Erdos607
