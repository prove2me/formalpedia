-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_5_partition_from_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:32.899859+00:00
-- url     : https://prove2.me/submissions/a1e5eb23-2825-4b8c-ae0d-7425dbf0fa14

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {α : Type} [DecidableEq α] {V : Finset α} (π : Finpartition V) :
    (∀ X : Finset α,
      (X ∈ π.parts.powerset.image (fun S => S.sup id) ∧ X.Nonempty ∧
        ∀ Y ∈ π.parts.powerset.image (fun S => S.sup id), Y.Nonempty → Y ⊆ X → Y = X) ↔
      X ∈ π.parts) ∧
    (∀ π' : Finpartition V,
      π.parts.powerset.image (fun S => S.sup id) = π'.parts.powerset.image (fun S => S.sup id) →
      π = π') := by
  -- the characterization holds for every finite partition
  have key : ∀ (P : Finpartition V) (X : Finset α),
      (X ∈ P.parts.powerset.image (fun S => S.sup id) ∧ X.Nonempty ∧
        ∀ Y ∈ P.parts.powerset.image (fun S => S.sup id), Y.Nonempty → Y ⊆ X → Y = X) ↔
      X ∈ P.parts := by
    intro P X
    have hne : ∀ C ∈ P.parts, C.Nonempty := fun C hC =>
      Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
    -- a nonempty union of parts contains a whole part meeting any of its points
    have hmem : ∀ S ⊆ P.parts, ∀ y ∈ S.sup id, ∃ D ∈ S, y ∈ D := by
      intro S _ y hy
      simpa using (Finset.mem_sup.mp hy)
    constructor
    · rintro ⟨hX, ⟨x, hx⟩, hmin⟩
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
      rw [mem_powerset] at hS
      obtain ⟨C, hCS, hxC⟩ := hmem S hS x hx
      have hC : C ∈ P.parts := hS hCS
      have hCimg : C ∈ P.parts.powerset.image (fun S => S.sup id) :=
        mem_image.mpr ⟨{C}, by simpa using hC, by simp⟩
      have hsub : C ⊆ S.sup id := by
        have := Finset.le_sup (f := id) hCS
        exact this
      rw [← hmin C hCimg (hne C hC) hsub]
      exact hC
    · intro hX
      refine ⟨mem_image.mpr ⟨{X}, by simpa using hX, by simp⟩, hne X hX, ?_⟩
      intro Y hY ⟨y, hy⟩ hYX
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hY
      rw [mem_powerset] at hS
      obtain ⟨D, hDS, hyD⟩ := hmem S hS y hy
      have hD : D ∈ P.parts := hS hDS
      have hDX : D = X := by
        by_contra hDX
        have hdisj : Disjoint D X := P.disjoint hD hX hDX
        exact Finset.disjoint_left.mp hdisj hyD (hYX hy)
      apply le_antisymm hYX
      rw [← hDX]
      exact Finset.le_sup (f := id) hDS
  refine ⟨key π, ?_⟩
  intro π' himg
  apply Finpartition.ext
  ext C
  rw [← key π C, ← key π' C, himg]
