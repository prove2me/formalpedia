-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso_fac_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:55.655318+00:00
-- url     : https://prove2.me/submissions/afc346d6-7099-4d54-93a2-52d6f800c016

import Mathlib
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso_fac_resolution`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace (injectiveCoefficientHom)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Higher direct images as right derived functors, on resolutions -/
theorem _root_.solution
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ) :
    (higherDirectImageRightDerivedNatIso f (n + 1)).hom.app F =
      (higherDirectImageIsoHomology f R n).hom ≫
        (R.isoRightDerivedObj (smallEtalePushforward f) (n + 1)).inv := by
  let P₀ := smallEtalePushforward f
  let R₀ := injectiveResolution F
  let φ := injectiveCoefficientHom R₀ R (𝟙 F)
  let h := HomologicalComplex.homologyMap
    ((P₀.mapHomologicalComplex (.up ℕ)).map φ.hom) (n + 1)
  have ha := higherDirectImageIsoHomology_naturality f φ n
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at ha
  have hb := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 F) R₀ R φ.hom
    (InjectiveResolution.desc_commutes_zero (𝟙 F) R R₀) P₀ (n + 1)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hb
  change (higherDirectImageIsoHomology f R₀ n).hom ≫
    (R₀.isoRightDerivedObj P₀ (n + 1)).inv = _
  calc
    _ = (higherDirectImageIsoHomology f R₀ n).hom ≫
        (h ≫ (R.isoRightDerivedObj P₀ (n + 1)).inv) :=
      congrArg ((higherDirectImageIsoHomology f R₀ n).hom ≫ ·) hb
    _ = ((higherDirectImageIsoHomology f R₀ n).hom ≫ h) ≫
        (R.isoRightDerivedObj P₀ (n + 1)).inv := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ (R.isoRightDerivedObj P₀ (n + 1)).inv) ha.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
