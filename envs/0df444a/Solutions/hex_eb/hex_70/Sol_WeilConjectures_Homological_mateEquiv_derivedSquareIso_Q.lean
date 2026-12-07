-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_derivedSquareIso_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:34:57.787179+00:00
-- url     : https://prove2.me/submissions/f790fb22-f90b-4309-9d89-932c21b8896e

import Mathlib
import Theorems.hex_5e.hex_ea.Thm_WeilConjectures_Homological_derivedSquareIso_hom_Q
import Theorems.hex_8c.hex_a3.Thm_WeilConjectures_Homological_exactDerivedAdjunction_unit_Q
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_derivedSquareIso_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
open private WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction from Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

namespace WeilConjectures.Homological

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

end

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

/-- Mates of exact adjunctions lift to derived categories, on the image of a complex -/
theorem _root_.solution (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.map ((exactDerivedAdjunction a₁).unit.app (DerivedCategory.Q.obj K)) ≫
        (derivedSquareIso β).hom.app (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      (exactDerivedAdjunction a₂).unit.app (G.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        R₂.mapDerivedCategory.map ((derivedSquareIso α).hom.app (DerivedCategory.Q.obj K)) := by

  have e1 : (exactDerivedAdjunction a₂).unit.app (G.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      G.mapDerivedCategoryFactors.hom.app K ≫
        (exactDerivedAdjunction a₂).unit.app (DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj K)) ≫
        R₂.mapDerivedCategory.map (L₂.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app K)) := by
    have n := (exactDerivedAdjunction a₂).unit.naturality (G.mapDerivedCategoryFactors.inv.app K)
    simp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at n
    rw [← n, Iso.hom_inv_id_app_assoc]

  have e2 : (derivedSquareIso β).hom.app (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      G.mapDerivedCategory.map (R₁.mapDerivedCategory.map (L₁.mapDerivedCategoryFactors.hom.app K)) ≫
        (derivedSquareIso β).hom.app (DerivedCategory.Q.obj ((L₁.mapHomologicalComplex _).obj K)) ≫
        R₂.mapDerivedCategory.map (H.mapDerivedCategory.map (L₁.mapDerivedCategoryFactors.inv.app K)) := by
    have n := (derivedSquareIso β).hom.naturality (L₁.mapDerivedCategoryFactors.inv.app K)
    simp only [Functor.comp_map, Functor.comp_obj] at n
    rw [← n, ← G.mapDerivedCategory.map_comp_assoc, ← R₁.mapDerivedCategory.map_comp,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

  have hc : (G.mapHomologicalComplex _).map
        ((WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a₁).unit.app K) ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (R₁ ⋙ G)) (ComplexShape.up ℤ)).hom.app
            ((L₁.mapHomologicalComplex _).obj K) ≫
          (NatIso.mapHomologicalComplex β (ComplexShape.up ℤ)).hom.app ((L₁.mapHomologicalComplex _).obj K) ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ R₂)) (ComplexShape.up ℤ)).inv.app
            ((L₁.mapHomologicalComplex _).obj K)) =
      (WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a₂).unit.app ((G.mapHomologicalComplex _).obj K) ≫
        (R₂.mapHomologicalComplex _).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ L₂)) (ComplexShape.up ℤ)).hom.app K ≫
            (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app K ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (L₁ ⋙ H)) (ComplexShape.up ℤ)).inv.app K) := by
    ext n
    change G.map (a₁.unit.app (K.X n)) ≫ (𝟙 _ ≫ β.hom.app (L₁.obj (K.X n)) ≫ 𝟙 _) =
      a₂.unit.app (G.obj (K.X n)) ≫ R₂.map (𝟙 _ ≫ α.hom.app (K.X n) ≫ 𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
    rw [← hβ]
    exact unit_mateEquiv a₁ a₂ α.hom (K.X n)
  rw [e1, e2, exactDerivedAdjunction_unit_Q, exactDerivedAdjunction_unit_Q, derivedSquareIso_hom_Q,
    derivedSquareIso_hom_Q]
  simp only [Functor.comp_obj, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  rw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
  have n3 := R₂.mapDerivedCategoryFactors.inv.naturality
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ L₂)) (ComplexShape.up ℤ)).hom.app K ≫
      (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (L₁ ⋙ H)) (ComplexShape.up ℤ)).inv.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at n3
  rw [R₂.mapDerivedCategory.map_comp (DerivedCategory.Q.map _), ← reassoc_of% n3,
    ← DerivedCategory.Q.map_comp_assoc, ← DerivedCategory.Q.map_comp_assoc, hc]
  rfl

end Mate

end WeilConjectures.Homological
end

end
