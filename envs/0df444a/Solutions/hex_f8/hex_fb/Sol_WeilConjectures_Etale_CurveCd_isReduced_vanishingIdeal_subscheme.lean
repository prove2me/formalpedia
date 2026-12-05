-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.isReduced_vanishingIdeal_subscheme
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:48.331427+00:00
-- url     : https://prove2.me/submissions/121b78b4-0717-4f39-bf0d-f70b4ec1a04a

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
# Solution of `WeilConjectures.Etale.CurveCd.isReduced_vanishingIdeal_subscheme`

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

section Skeleton

/-- The closed subscheme cut out by the vanishing ideal of a closed set is reduced -/
theorem _root_.solution {X : Scheme.{0}} (C : TopologicalSpace.Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have : ∀ U : X.affineOpens, IsReduced (I.subschemeCover.openCover.X U) := fun U ↦ by
    have : _root_.IsReduced (Γ(X, U.1) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _)
    exact inferInstanceAs (IsReduced (Spec (.of (Γ(X, U.1) ⧸ I.ideal U))))
  exact IsReduced.of_openCover (𝒰 := I.subschemeCover.openCover)

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
