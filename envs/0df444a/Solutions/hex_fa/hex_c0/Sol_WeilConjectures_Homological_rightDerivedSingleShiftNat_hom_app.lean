-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedSingleShiftNat_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:07.552318+00:00
-- url     : https://prove2.me/submissions/39000d51-ac8d-463d-b732-58f46da7b99b

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedSingleShiftNat_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rfShift)


open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

namespace WeilConjectures.Homological

local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat

section Lecture

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

/-- Components of the one-step shift identification of a right derived functor -/
theorem _root_.solution (i q : ℤ) (N : A) :
    (sN P i q).hom.app N =
      (DerivedCategory.Plus.homologyFunctor C q).map (P.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
        (DerivedCategory.Plus.homologyFunctor C q).map
          ((rfShift P).app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
        ((DerivedCategory.Plus.homologyFunctor C 0).shiftIso 1 q (q + 1) (by omega)).hom.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat]

end Lecture

section Pas

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

end Pas

end WeilConjectures.Homological
end

end
