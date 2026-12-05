-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_const_map_eSec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:09.621459+00:00
-- url     : https://prove2.me/submissions/4fe1dd39-334b-4336-9d2c-48c37a056ab7

import Mathlib
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_const_map_eSec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale

universe u

variable {X : Scheme.{u}}

/-- A coefficient map multiplies the canonical section -/
theorem _root_.solution (R : X.Etale) {N N' : ℕ} (φ : zmodAb.{u} N ⟶ zmodAb.{u} N') (k : ℤ)
    (hk : φ (ULift.up 1) = k • ULift.up 1) :
    ((shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ)).hom.app (op R)
        (eSec R N) = k • eSec R N' := by
  let Φ := (shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ)
  have hinj : Function.Injective ((genSheaf R N').obj.map (isoTop R).hom.op) := by
    intro x y hxy
    have := congrArg ((genSheaf R N').obj.map (isoTop R).inv.op) hxy
    rwa [← FilteredColim.presheaf_map_comp_apply, ← FilteredColim.presheaf_map_comp_apply,
      Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id] at this
  apply hinj
  rw [map_zsmul, ← eSec'_eq, ← NatTrans.naturality_apply Φ.hom, ← eSec'_eq]

  have h1 : Φ.hom.app (op ((etaleMap R.hom).obj (termObj R.left)))
      (((shriekAdj R.hom).unit.app (const R.left (zmodAb N))).hom.app (op (termObj R.left))
        ((cAdj R).unit.app (zmodAb N) (ULift.up 1))) =
      ((shriekAdj R.hom).unit.app (const R.left (zmodAb N'))).hom.app (op (termObj R.left))
        (((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ).hom.app (op (termObj R.left))
          ((cAdj R).unit.app (zmodAb N) (ULift.up 1))) :=
    (congrArg (fun m => m.hom.app (op (termObj R.left)) ((cAdj R).unit.app (zmodAb N) (ULift.up 1)))
      ((shriekAdj R.hom).unit.naturality ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ))).symm
  have h2 : ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ).hom.app (op (termObj R.left))
      ((cAdj R).unit.app (zmodAb N) (ULift.up 1)) = (cAdj R).unit.app (zmodAb N') (φ (ULift.up 1)) :=
    (congrArg (fun m => m (ULift.up 1)) ((cAdj R).unit.naturality φ)).symm
  change Φ.hom.app _ (((shriekAdj R.hom).unit.app (const R.left (zmodAb N))).hom.app (op (termObj R.left))
      ((cAdj R).unit.app (zmodAb N) (ULift.up 1))) = _
  refine h1.trans ?_
  rw [h2, hk, map_zsmul, map_zsmul]
  rfl

end WeilConjectures.Etale
end

end
