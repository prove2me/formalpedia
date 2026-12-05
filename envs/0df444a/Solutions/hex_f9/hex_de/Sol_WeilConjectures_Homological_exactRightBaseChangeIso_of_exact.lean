-- Prove2me | solution 1 for WeilConjectures.Homological.exactRightBaseChangeIso_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:01.270218+00:00
-- url     : https://prove2.me/submissions/71618381-4632-4427-a8f3-dca142e56104

import Mathlib
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_c5.hex_d8.Thm_WeilConjectures_Homological_exactRightBaseChangeIso_fac
import Theorems.hex_95.hex_ce.Thm_WeilConjectures_Homological_plusSquareIso_hom_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactRightBaseChangeIso_of_exact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedExactNatIso_unit)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_hom_app_quotient mapHomotopyCategoryPlusCompIso_inv_app_quotient)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]

omit [EnoughInjectives C] in

/-- The derived exchange of exact functors is the lifted square -/
theorem _root_.solution (β : R₁ ⋙ G ≅ H ⋙ R₂) :
    Functor.whiskerRight (rightDerivedExactNatIso R₁).inv (pullPlus G) ≫ (exactRightBaseChangeIso β).hom ≫
        Functor.whiskerLeft (pullPlus H) (rightDerivedExactNatIso R₂).hom =
      (plusSquareIso β).hom := by
  refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso B) fun K ↦ ?_
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  set N := (HomotopyCategory.Plus.quotient B).obj L
  have h1 : (pullFactors R₁).inv.app N ≫ (rightDerivedExactNatIso R₁).inv.app (DerivedCategory.Plus.Qh.obj N) =
      R₁.rightDerivedFunctorPlusUnit.app N := by
    rw [← rightDerivedExactNatIso_unit R₁ N, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have h2 := (rightDerivedExactNatIso R₂).hom.naturality ((pullFactors H).inv.app N)
  have h3 := rightDerivedExactNatIso_unit R₂ (H.mapHomotopyCategoryPlus.obj N)
  have hf := exactRightBaseChangeIso_fac β N
  rw [← cancel_epi ((pullFactors G).inv.app (R₁.mapHomotopyCategoryPlus.obj N) ≫
    (pullPlus G).map ((pullFactors R₁).inv.app N))]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc]
  rw [← Functor.map_comp_assoc, h1, reassoc_of% hf]
  erw [h2, reassoc_of% h3]
  erw [plusSquareIso_hom_app_quotient β L]
  erw [Iso.inv_hom_id_app_assoc]
  congr 2
  dsimp only [mapHomotopyCategoryPlusExchange]
  rw [NatTrans.comp_app, mapHomotopyCategoryPlusCompIso_hom_app_quotient,
    mapHomotopyCategoryPlusCompIso_inv_app_quotient, ← Functor.map_comp]
  congr 1
  ext n
  simp
  erw [Category.comp_id]

end WeilConjectures.Homological
end

end
