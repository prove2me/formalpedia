-- Prove2me | solution 1 for WeilConjectures.Etale.shriekIdIso_comp_eqToHom_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:02.02522+00:00
-- url     : https://prove2.me/submissions/240c5f7b-8e76-4a26-a16c-d8495489c46e

import Mathlib
import Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left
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
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekIdIso_comp_eqToHom_eq_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- A loop of identity isomorphisms of extension by zero is the identity -/
theorem _root_.solution (X : Scheme.{0}) (Λ : SmallEtaleAbelianSheaf X)
    (e : (shriek (𝟙 X ≫ 𝟙 X)).obj Λ = (shriek (𝟙 X)).obj Λ) :
    eqToHom e ≫ (shriekIdIso X).hom.app Λ ≫ ((shriekIdIso X).inv.app Λ ≫
      (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj Λ) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app Λ) = 𝟙 _ := by
  have h := congrArg (fun α => α.app Λ) (shriekCompIso_id_left (𝟙 X))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, eqToHom_app,
    Category.comp_id] at h
  have n := (shriekIdIso X).hom.naturality ((shriekIdIso X).hom.app Λ)
  simp only [Functor.id_map] at n
  have n' : (shriek (𝟙 X)).map ((shriekIdIso X).hom.app Λ) =
      (shriekIdIso X).hom.app ((shriek (𝟙 X)).obj Λ) := by
    rw [← cancel_mono ((shriekIdIso X).hom.app Λ)]
    exact n
  have he : eqToHom e = (shriekCompIso (𝟙 X) (𝟙 X)).hom.app Λ ≫
      (shriekIdIso X).hom.app ((shriek (𝟙 X)).obj Λ) := by
    rw [← n']
    exact h.symm.trans (congrArg _ (Category.comp_id _))
  rw [he]
  simp

end WeilConjectures.Etale
end

end
