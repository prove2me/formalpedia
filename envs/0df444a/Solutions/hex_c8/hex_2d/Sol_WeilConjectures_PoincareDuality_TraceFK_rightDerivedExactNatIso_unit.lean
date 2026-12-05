-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:39.757165+00:00
-- url     : https://prove2.me/submissions/7de9eecb-6f06-40ca-8a86-515d1cca14f7

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Glue (isIso_rightDerivedFunctorPlusUnit_of_exact)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [EnoughInjectives A]

/-- The unit of the derived functor of an exact functor -/
theorem _root_.solution (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors F).inv.app K := by
  let Q : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A := DerivedCategory.Plus.Qh
  let W := HomotopyCategory.Plus.quasiIso A
  let H := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let η := F.rightDerivedFunctorPlusUnit
  letI (J : HomotopyCategory.Plus A) : IsIso (η.app J) :=
    isIso_rightDerivedFunctorPlusUnit_of_exact F J
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  letI : Localization.Lifting Q W H F.rightDerivedFunctorPlus := ⟨(asIso η).symm⟩
  letI : Localization.Lifting Q W H (pullPlus F) := ⟨pullFactors F⟩
  change η.app K ≫
      (Localization.liftNatIso Q W H H F.rightDerivedFunctorPlus (pullPlus F)
        (Iso.refl H)).hom.app (Q.obj K) = (pullFactors F).inv.app K
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  change (asIso η).hom.app K ≫
      ((asIso η).inv.app K ≫ NatTrans.app (𝟙 H) K ≫ (pullFactors F).inv.app K) =
    (pullFactors F).inv.app K
  simp only [NatTrans.id_app, Category.id_comp, Iso.hom_inv_id_app_assoc]
  exact Category.id_comp _

variable [EnoughInjectives B]

end WeilConjectures.PoincareDuality.TraceFK
end

end
