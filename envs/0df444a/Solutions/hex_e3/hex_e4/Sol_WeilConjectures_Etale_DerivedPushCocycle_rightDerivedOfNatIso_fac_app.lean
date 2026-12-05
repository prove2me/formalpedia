-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_fac_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:35.140152+00:00
-- url     : https://prove2.me/submissions/169802fb-244c-4806-b9d5-8eff6457a9ac

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_fac_app`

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

omit [EnoughInjectives B] in
/-- The isomorphism of right derived functors induced by a natural isomorphism, read through the units -/
@[reassoc]
theorem _root_.solution {F G : A ⥤ B} [F.Additive] [G.Additive] (a : F ≅ G)
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          (((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
            Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app K) ≫
        G.rightDerivedFunctorPlusUnit.app K := by
  dsimp only [rightDerivedOfNatIso]
  exact Functor.rightDerivedNatTrans_app _ _ F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) _ K

end WeilConjectures.Etale.DerivedPushCocycle
end

end
