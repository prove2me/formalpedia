-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_counit_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:38.590492+00:00
-- url     : https://prove2.me/submissions/29243964-e74e-4536-a9b8-d1abc67290ba

import Mathlib
import Theorems.hex_86.hex_ce.Thm_WeilConjectures_Homological_mapHomotopyCategoryAdjunction_counit_app_quotient
import Theorems.hex_bd.hex_eb.Thm_WeilConjectures_Homological_iota_map_mapHomotopyCategoryPlusAdjunction_counit_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_counit_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}
  {L₁ : C ⥤ D}
  {R₁ : D ⥤ C}
  {L₂ : E ⥤ F}
  {R₂ : F ⥤ E}

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY]
  [Category* HY']
  [Category* HX]
  [Category* HX']
  [Category* DY]
  [Category* DY']
  [Category* DX]
  [Category* DX']
  {Rf : DY ⥤ DX}
  {Rf' : DY' ⥤ DX'}
  {Lg : DX ⥤ DX'}
  {Rg : DX' ⥤ DX}
  {Rg' : DY' ⥤ DY}
  (A : Lg ⊣ Rg)
  (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- The counit of an adjunction of exact functors on bounded below homotopy categories -/
theorem _root_.solution (adj : F ⊣ G)
    (M : CochainComplex.Plus D) :
    (mapHomotopyCategoryPlusAdjunction adj).counit.app ((HomotopyCategory.Plus.quotient D).obj M) =
      (HomotopyCategory.Plus.quotient D).map
        (X := F.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj M)) (Y := M)
        (ObjectProperty.homMk ((mapHomologicalComplexCounit adj (ComplexShape.up ℤ)).app M.obj)) := by
  apply (HomotopyCategory.Plus.ι D).map_injective
  rw [WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_counit_app]
  erw [mapHomotopyCategoryAdjunction_counit_app_quotient adj (ComplexShape.up ℤ) M.obj]
  have h1 : (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app M.obj = 𝟙 _ := rfl
  have h2 : (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.obj) = 𝟙 _ := rfl
  rw [h1, h2]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  rfl

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological
end

end
