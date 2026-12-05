-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_plusSquareIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:02.577571+00:00
-- url     : https://prove2.me/submissions/92d95a3f-22e0-4cf0-9178-29c4c40538bd

import Mathlib
import Theorems.hex_47.hex_f8.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_counit_fac
import Theorems.hex_96.hex_ab.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_unit_fac
import Theorems.hex_c5.hex_d8.Thm_WeilConjectures_Homological_exactRightBaseChangeIso_fac
import Theorems.hex_b2.hex_83.Thm_WeilConjectures_Homological_mateEquiv_symm_derived_fac
import Theorems.hex_4a.hex_a5.Thm_WeilConjectures_Homological_mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient
import Theorems.hex_95.hex_ce.Thm_WeilConjectures_Homological_plusSquareIso_hom_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_plusSquareIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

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

end Echange

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

omit [EnoughInjectives C] in

/-- Mates of exact adjunctions lift to $D^+$ -/
theorem _root_.solution (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv adj₁ adj₂ α.hom = β.hom) :
    mateEquiv (exactLeftDerivedRightAdjunction adj₁) (exactLeftDerivedRightAdjunction adj₂)
      (plusSquareIso α).hom = (exactRightBaseChangeIso β).hom := by
  have hα : (mateEquiv adj₁ adj₂).symm β.hom = α.hom := by
    rw [← hβ, Equiv.symm_apply_apply]
  rw [← Equiv.eq_symm_apply]
  refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)
    (τ := (plusSquareIso α).hom)
    (τ' := ((mateEquiv (exactLeftDerivedRightAdjunction adj₁)
      (exactLeftDerivedRightAdjunction adj₂)).symm (exactRightBaseChangeIso β).hom).natTrans)
    fun K ↦ ?_
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  rw [← cancel_epi ((pullPlus L₂).map ((pullFactors G).inv.app
    ((HomotopyCategory.Plus.quotient A).obj L)))]
  rw [plusSquareIso_hom_app_quotient]
  erw [mateEquiv_symm_derived_fac (mapHomotopyCategoryPlusAdjunction adj₁)
    (mapHomotopyCategoryPlusAdjunction adj₂) (exactLeftDerivedRightAdjunction adj₁)
    (exactLeftDerivedRightAdjunction adj₂) (mapHomotopyCategoryPlusExchange β)
    (exactRightBaseChangeIso β).hom (pullFactors G).inv (pullFactors H).inv
    R₂.rightDerivedFunctorPlusUnit R₁.rightDerivedFunctorPlusUnit (pullFactors L₂) (pullFactors L₁)
    (fun K ↦ exactLeftDerivedRightAdjunction_unit_fac adj₁ K)
    (fun M ↦ exactLeftDerivedRightAdjunction_counit_fac adj₂ M)
    (fun N ↦ exactRightBaseChangeIso_fac β N)]
  rw [mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient, hα]
  rfl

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
