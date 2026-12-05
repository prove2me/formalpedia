-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:06.662513+00:00
-- url     : https://prove2.me/submissions/4ad33a5b-e03d-4718-a1cd-11f594cf0e5f

import Mathlib
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_31.hex_71.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_assoc
import Theorems.hex_b6.hex_08.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_left
import Theorems.hex_16.hex_13.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_right
import Theorems.hex_82.hex_03.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_eqToIso_pushforward
import Theorems.hex_47.hex_75.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_hom_comp_hom_assoc
import Theorems.hex_a2.hex_2a.Thm_WeilConjectures_Etale_DerivedPushCocycle_smallEtalePushforwardComp_symm_cocycle

attribute [local instance] WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_assoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

section Schemes

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Cocycle condition for the composition isomorphisms of derived pushforwards -/
theorem _root_.solution {X Y Z W : Scheme.{0}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) :
    (derivedPushCompositionNatIso (r ≫ q) p).hom ≫
        Functor.whiskerRight (derivedPushCompositionNatIso r q).hom (derivedPush p) ≫
          (Functor.associator _ _ _).hom =
      eqToHom (congrArg (fun m ↦ derivedPush m) (Category.assoc r q p)) ≫
        (derivedPushCompositionNatIso r (q ≫ p)).hom ≫
          Functor.whiskerLeft (derivedPush r) (derivedPushCompositionNatIso q p).hom := by
  rw [derivedPushCompositionNatIso_hom_eq (r ≫ q) p, derivedPushCompositionNatIso_hom_eq r q,
    derivedPushCompositionNatIso_hom_eq r (q ≫ p), derivedPushCompositionNatIso_hom_eq q p,
    Functor.whiskerRight_comp, Functor.whiskerLeft_comp]
  simp only [Category.assoc (obj := DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤
    DerivedCategory.Plus (SmallEtaleAbelianSheaf W))]
  rw [← rightDerivedCompositionNatIso_naturality_left_assoc, rightDerivedCompositionNatIso_assoc,
    ← rightDerivedCompositionNatIso_naturality_right_assoc,
    ← rightDerivedOfNatIso_eqToIso_pushforward (Category.assoc r q p)]
  rw [rightDerivedOfNatIso_hom_comp_hom_assoc (smallEtalePushforwardComp (r ≫ q) p).symm,
    rightDerivedOfNatIso_hom_comp_hom_assoc (smallEtalePushforwardComp r (q ≫ p)).symm,
    rightDerivedOfNatIso_hom_comp_hom_assoc (eqToIso _), smallEtalePushforwardComp_symm_cocycle r q p]

end Schemes

end WeilConjectures.Etale.DerivedPushCocycle
end

end
