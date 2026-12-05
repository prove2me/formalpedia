-- Prove2me | solution 1 for WeilConjectures.Etale.genArrow_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:25.198374+00:00
-- url     : https://prove2.me/submissions/2b0c3972-f009-4a85-aae5-44745acb131f

import Mathlib
import Theorems.hex_77.hex_4d.Thm_WeilConjectures_Etale_genArrow_eSec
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
# Solution of `WeilConjectures.Etale.genArrow_comp`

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

/-- The generator maps are compatible with composition -/
theorem _root_.solution {Q R S : X.Etale} (f : Q ⟶ R) (g : R ⟶ S) (N : ℕ) :
    genArrow (f ≫ g) N = genArrow f N ≫ genArrow g N := by
  apply hom_ext_eSec
  rw [genArrow_eSec]
  change _ = (genArrow g N).hom.app (op Q) ((genArrow f N).hom.app (op Q) (eSec Q N))
  rw [genArrow_eSec, NatTrans.naturality_apply (genArrow g N).hom, genArrow_eSec, op_comp,
    CategoryTheory.Functor.map_comp]
  rfl

end WeilConjectures.Etale
end

end
