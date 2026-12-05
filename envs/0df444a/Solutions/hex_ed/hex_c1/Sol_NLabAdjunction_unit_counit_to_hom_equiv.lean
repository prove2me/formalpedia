-- Prove2me | solution 1 for NLabAdjunction.unit_counit_to_hom_equiv
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:24:29.299438+00:00
-- url     : https://prove2.me/submissions/fe1aaf3a-d1b9-4b14-8ac5-c312b791f5ce

import Mathlib.CategoryTheory.Adjunction.Basic
open CategoryTheory

theorem solution.{u₁, v₁, u₂, v₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C) : Nonempty (Adjunction.CoreUnitCounit F G) → Nonempty (Adjunction.CoreHomEquiv F G) := by
  rintro ⟨h⟩
  let adj := Adjunction.mkOfUnitCounit h
  exact ⟨{ homEquiv := fun X Y => adj.homEquiv X Y
           homEquiv_naturality_left_symm := fun f g => adj.homEquiv_naturality_left_symm f g
           homEquiv_naturality_right := fun f g => adj.homEquiv_naturality_right f g }⟩
