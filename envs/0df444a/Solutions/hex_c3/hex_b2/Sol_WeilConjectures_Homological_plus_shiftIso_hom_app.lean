-- Prove2me | solution 1 for WeilConjectures.Homological.plus_shiftIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:07.379388+00:00
-- url     : https://prove2.me/submissions/049859c4-9eac-48e3-88bb-4f761e426f6a

import Mathlib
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
# Solution of `WeilConjectures.Homological.plus_shiftIso_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


omit [HasDerivedCategory B] in

/-- The shift identification of cohomology in $D^+$ and in $D$ -/
theorem _root_.solution (n a a' : ℤ) (h : n + a = a') (Y : DerivedCategory.Plus A) :
    ((DerivedCategory.Plus.homologyFunctor A 0).shiftIso n a a' h).hom.app Y =
      (DerivedCategory.homologyFunctor A a).map ((DerivedCategory.Plus.ι.commShiftIso n).hom.app Y) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app
          (DerivedCategory.Plus.ι.obj Y) := by
  change (((Functor.ShiftSequence.leftComp (π := DerivedCategory.Plus.ι)
      (H := DerivedCategory.homologyFunctor A 0) (Iso.refl _) ℤ).shiftIso n a a' h).hom.app Y) = _
  simp [Functor.ShiftSequence.leftComp_shiftIso]
  exact Category.id_comp _

end Plus

end WeilConjectures.Homological
end

end
