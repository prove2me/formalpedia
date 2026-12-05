-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.topologicalKrullDim_closure_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:19:37.870166+00:00
-- url     : https://prove2.me/submissions/60041ee9-f85d-4737-90fa-46d625f64453

import Mathlib
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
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
# Solution of `WeilConjectures.Etale.RfShriek.topologicalKrullDim_closure_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The closure of an open subscheme has no larger dimension -/
theorem _root_.solution {K : Type} [Field K] {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    topologicalKrullDim ↥(closure (Set.range j.base)) ≤ topologicalKrullDim U :=
  DimClosure.topologicalKrullDim_closure_range_le j g

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek
end

end
