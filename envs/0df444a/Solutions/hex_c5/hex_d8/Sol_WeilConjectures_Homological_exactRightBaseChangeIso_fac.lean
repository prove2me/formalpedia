-- Prove2me | solution 1 for WeilConjectures.Homological.exactRightBaseChangeIso_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:35.016634+00:00
-- url     : https://prove2.me/submissions/1909919b-3485-4d83-bed8-db72da66092c

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_7c.hex_ee.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPostExactNatIso_unit
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactRightBaseChangeIso_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedPostExactNatIso rightDerivedExactNatIso_unit rightDerivedPostExactNatIso_unit)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_hom_app_quotient mapHomotopyCategoryPlusCompIso_inv_app_quotient mapHomotopyCategoryPlusIso_hom_app_quotient rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Lecture

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C'] (P : C ⥤ C') [P.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

end Lecture

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

end Carre

section Echange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]

omit [EnoughInjectives C] in

/-- The derived exchange of right adjoints read through the derived units -/
theorem _root_.solution (β : R₁ ⋙ G ≅ H ⋙ R₂) (N : HomotopyCategory.Plus B) :
    (pullFactors G).inv.app (R₁.mapHomotopyCategoryPlus.obj N) ≫
        (pullPlus G).map (R₁.rightDerivedFunctorPlusUnit.app N) ≫
          (exactRightBaseChangeIso β).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusExchange β).app N) ≫
        R₂.rightDerivedFunctorPlusUnit.app (H.mapHomotopyCategoryPlus.obj N) ≫
          R₂.rightDerivedFunctorPlus.map ((pullFactors H).inv.app N) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective N
  set N := (HomotopyCategory.Plus.quotient B).obj L
  have hp := rightDerivedPostExactNatIso_unit R₁ G N
  have e1 : (pullFactors G).inv.app (R₁.mapHomotopyCategoryPlus.obj N) ≫
        (pullPlus G).map (R₁.rightDerivedFunctorPlusUnit.app N) ≫
          (rightDerivedPostExactNatIso R₁ G).inv.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (R₁ ⋙ G))).hom.app N) ≫
        (R₁ ⋙ G).rightDerivedFunctorPlusUnit.app N := by
    rw [← cancel_mono ((rightDerivedPostExactNatIso R₁ G).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [hp, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
    erw [Category.comp_id]
  dsimp only [exactRightBaseChangeIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  rw [reassoc_of% e1, reassoc_of% (rightDerivedOfNatIso_fac_app β N),
    reassoc_of% (rightDerivedCompositionNatIso_fac_app H R₂ N),
    ← CategoryTheory.Functor.map_comp, rightDerivedExactNatIso_unit,
    ← DerivedCategory.Plus.Qh.map_comp_assoc, ← DerivedCategory.Plus.Qh.map_comp_assoc]
  congr 2
  rw [mapHomotopyCategoryPlusCompIso_hom_app_quotient, mapHomotopyCategoryPlusIso_hom_app_quotient,
    mapHomotopyCategoryPlusCompIso_inv_app_quotient]
  dsimp only [mapHomotopyCategoryPlusExchange]
  rw [NatTrans.comp_app, mapHomotopyCategoryPlusCompIso_hom_app_quotient,
    mapHomotopyCategoryPlusCompIso_inv_app_quotient, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 1
  ext n
  simp
  erw [Category.comp_id, Category.id_comp]

end Echange

section Mate

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives C]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]
  [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]

end Mate

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological

variable {U P U' P' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
