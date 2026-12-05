-- Prove2me | solution 1 for WeilConjectures.Etale.genArrow_const_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:26.045647+00:00
-- url     : https://prove2.me/submissions/f6610824-abc0-4c83-805c-1cec033f6759

import Mathlib
import Theorems.hex_77.hex_4d.Thm_WeilConjectures_Etale_genArrow_eSec
import Theorems.hex_c4.hex_d5.Thm_WeilConjectures_Etale_shriek_const_map_eSec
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
# Solution of `WeilConjectures.Etale.genArrow_const_map`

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

/-- The generator maps are natural in the coefficients -/
theorem _root_.solution {Q R : X.Etale} (f : Q ⟶ R) {N N' : ℕ} (φ : zmodAb.{u} N ⟶ zmodAb.{u} N') (k : ℤ)
    (hk : φ (ULift.up 1) = k • ULift.up 1) :
    genArrow f N ≫ (shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ) =
      (shriek Q.hom).map ((constantSheaf (smallEtaleSiteTopology Q.left) Ab.{u + 1}).map φ) ≫ genArrow f N' := by
  apply hom_ext_eSec
  change _ = (genArrow f N').hom.app (op Q) (((shriek Q.hom).map
    ((constantSheaf (smallEtaleSiteTopology Q.left) Ab.{u + 1}).map φ)).hom.app (op Q) (eSec Q N))
  rw [shriek_const_map_eSec Q φ k hk, map_zsmul, genArrow_eSec]
  change ((shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ)).hom.app (op Q)
    ((genArrow f N).hom.app (op Q) (eSec Q N)) = _
  rw [genArrow_eSec, NatTrans.naturality_apply, shriek_const_map_eSec R φ k hk, map_zsmul]

end WeilConjectures.Etale
end

end
