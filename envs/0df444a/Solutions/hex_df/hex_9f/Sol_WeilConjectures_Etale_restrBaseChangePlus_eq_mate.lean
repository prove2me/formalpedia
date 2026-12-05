-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChangePlus_eq_mate
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:48.66902+00:00
-- url     : https://prove2.me/submissions/6a1acb5d-8d3a-471a-a3c2-ac9a060fe899

import Mathlib
import Theorems.hex_d3.hex_60.Thm_WeilConjectures_Homological_mateEquiv_plusSquareIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChangePlus_eq_mate`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits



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
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {i : P' ⟶ P} {u : U' ⟶ U}
  {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)

/-- The open restriction base change is the mate of the derived open base change -/
theorem _root_.solution :
    (restrBaseChangePlus h).hom =
      (mateEquiv (derivedPullPushAdjunction i) (derivedPullPushAdjunction u)).symm
        (derivedPushOpenBaseChangeNatIso j' u i j h.flip).hom := by
  let _ : PreservesFiniteLimits (shriek j') := RfShriek.preservesFiniteLimits_shriek j'
  let _ : (restr j').PreservesInjectiveObjects := ⟨fun {_} _ ↦
    Injective.injective_of_adjoint (shriekAdj j') _⟩
  refine (Equiv.eq_symm_apply _).2 ?_
  exact mateEquiv_plusSquareIso (smallEtalePullbackPushforwardAdjunction i)
    (smallEtalePullbackPushforwardAdjunction u) (restrBaseChangeIso h)
    (restrCartesianPushforwardIso j i u j' h) (Equiv.apply_symm_apply _ _)

end WeilConjectures.Etale
end

end
