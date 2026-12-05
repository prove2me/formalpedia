-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.pullbackCoeff_eq_finite_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:22.753695+00:00
-- url     : https://prove2.me/submissions/5e19c348-f89b-44a2-b043-def3088fa6b2

import Mathlib
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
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
# Solution of `WeilConjectures.CurveTrace.Nonreduced.pullbackCoeff_eq_finite_cohomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Pullback along a finite map through a coefficient map is cohomology of the pushforward -/
theorem _root_.solution
    {Y Z : Scheme.{0}} (a : Z ⟶ Y) [IsFinite a]
    {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Z}
    (β : F ⟶ (smallEtalePushforward a).obj G) (q : ℕ) (x : F.H q) :
    pullbackCoeff a β q x = HFinite a G q (Sheaf.H.map β q x) := by
  simp only [pullbackCoeff, HFinite, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply,
    Sheaf.H.map_apply, extAdj_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    flat, Adjunction.homEquiv_counit]

end WeilConjectures.CurveTrace.Nonreduced
end

end
