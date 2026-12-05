-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.isFinite_of_proper_dimZero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:46.139475+00:00
-- url     : https://prove2.me/submissions/5434e353-8c2e-4f5e-8245-a6e3ce1bd181

import Mathlib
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
# Solution of `WeilConjectures.Etale.CurveCd.isFinite_of_proper_dimZero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

/-- A proper scheme of dimension zero over an algebraically closed field is finite -/
theorem _root_.solution {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
    (hdim : topologicalKrullDim Z ≤ 0) : IsFinite c := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : Finite Z := finite_of_compact_of_discrete
  haveI : LocallyQuasiFinite c :=
    LocallyQuasiFinite.of_finite_preimage_singleton c fun _ ↦ Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite c

end WeilConjectures.Etale.CurveCd
end

end
