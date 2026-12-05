-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedExactNatIso_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:36.087764+00:00
-- url     : https://prove2.me/submissions/3db0a1bf-e04c-4d94-87ae-e3e0d3449807

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app
import Theorems.hex_b4.hex_ac.Thm_WeilConjectures_Homological_rfShift_compat_of_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedExactNatIso_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (Fh rfShift pullPlus pullFactors)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso)

namespace WeilConjectures.Homological

/-- The isomorphism $RI\cong I^+$ for an exact $I$ is compatible with the shift step -/
theorem _root_.solution {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (I : A ⥤ B) [I.Additive]
    [PreservesFiniteLimits I] [PreservesFiniteColimits I] :
    ShiftStep.Compat (rfShift I) (ShiftStep.ofCommShift (pullPlus I)) (rightDerivedExactNatIso I).hom := by
  have hfac (X : HomotopyCategory.Plus A) :
      I.rightDerivedFunctorPlusUnit.app X ≫ (rightDerivedExactNatIso I).hom.app (DerivedCategory.Plus.Qh.obj X) =
        (pullFactors I).inv.app X := by
    simp [rightDerivedExactNatIso]
  intro K
  refine rfShift_compat_of_unit I (pullPlus I) (ShiftStep.ofCommShift (pullPlus I))
    (rightDerivedExactNatIso I).hom (fun X ↦ ?_) K
  rw [reassoc_of% (hfac (X⟦(1 : ℤ)⟧)), hfac, ShiftStep.ofCommShift_app]
  have := NatTrans.shift_app_comm (pullFactors I).inv (1 : ℤ) X
  simp only [Fh, Functor.commShiftIso_comp_hom_app, Category.assoc] at this ⊢
  exact this.symm

end WeilConjectures.Homological
end

end
