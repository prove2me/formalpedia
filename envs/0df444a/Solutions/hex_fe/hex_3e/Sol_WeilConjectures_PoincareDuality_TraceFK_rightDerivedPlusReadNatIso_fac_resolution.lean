-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso_fac_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:28.49248+00:00
-- url     : https://prove2.me/submissions/5c9f9b47-c398-41f7-94f8-c1f0cd68d7c8

import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso_fac_resolution`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian
open WeilConjectures.CurveTrace (injectiveCoefficientHom)
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Reading derived functors on a chosen resolution -/
theorem _root_.solution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {X : A} (R : InjectiveResolution X) (n : ℕ) :
    (rightDerivedPlusReadNatIso F n).hom.app X =
      (derivedPushReadbackIso F R n).hom ≫ (R.isoRightDerivedObj F n).inv := by
  let R₀ := injectiveResolution X
  let φ := injectiveCoefficientHom R₀ R (𝟙 X)
  let h := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n
  have ha := derivedPushReadbackIso_naturality F φ n
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at ha
  have hb := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 X) R₀ R φ.hom
    (InjectiveResolution.desc_commutes_zero (𝟙 X) R R₀) F n
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hb
  change (derivedPushReadbackIso F R₀ n).hom ≫ (R₀.isoRightDerivedObj F n).inv = _
  calc
    _ = (derivedPushReadbackIso F R₀ n).hom ≫ (h ≫ (R.isoRightDerivedObj F n).inv) :=
      congrArg ((derivedPushReadbackIso F R₀ n).hom ≫ ·) hb
    _ = ((derivedPushReadbackIso F R₀ n).hom ≫ h) ≫ (R.isoRightDerivedObj F n).inv :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ (R.isoRightDerivedObj F n).inv) ha.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
