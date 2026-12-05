-- Prove2me | solution 1 for WeilConjectures.Etale.smallEtalePushforwardExchange_hom_eq_bcTheta
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:58.169961+00:00
-- url     : https://prove2.me/submissions/25a3b758-f373-4fbb-982e-63916f4352d2

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.smallEtalePushforwardExchange_hom_eq_bcTheta`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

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
  {f : HY ⥤ HX}
  {f' : HY' ⥤ HX'}
  {g : HX' ⥤ HX}
  {g' : HY' ⥤ HY}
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

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in

/-- Two constructions of the exchange of pushforwards agree -/
theorem _root_.solution (h : IsPullback g' f' f g) :
    (smallEtalePushforwardExchange h.w).hom = bcTheta h := by

  have he : (smallEtalePushforwardExchange h.w).hom =
      (smallEtalePushforwardComp g' f).hom ≫ eqToHom (congrArg smallEtalePushforward h.w) ≫
        (smallEtalePushforwardComp f' g).inv := rfl
  rw [he, ← Category.assoc, Iso.comp_inv_eq]
  ext H : 2
  have ht := WeilConjectures.HigherDirectImage.Res.theta_pushforwardComp h H
  have hw : (eqToHom (congrArg smallEtalePushforward h.w)).app H =
      eqToHom (congrArg (fun c ↦ (smallEtalePushforward c).obj H) h.w) := eqToHom_app _ _
  rw [NatTrans.comp_app, NatTrans.comp_app, hw]
  exact ht.symm

end WeilConjectures.Etale
end

end
