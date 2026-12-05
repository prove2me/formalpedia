-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.sheafHom_ext_of_fibre_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:36.640012+00:00
-- url     : https://prove2.me/submissions/0b897baf-ae11-4d35-9574-64709609559e

import Mathlib
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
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
# Solution of `WeilConjectures.CurveTrace.Nonreduced.sheafHom_ext_of_fibre_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in

/-- Over an algebraically closed field, maps of étale sheaves are determined by their stalks -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    {F G : SmallEtaleAbelianSheaf (Spec (.of K))} (f g : F ⟶ G)
    (h : (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map f =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map g) : f = g := by
  have hP := isConservative_pointSmallEtale_ulift (ι := Unit) (fun _ ↦ 𝟙 (Spec (.of K))) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨(), x, rfl⟩)
  refine (hP.jointlyFaithful Ab.{1}).map_injective (fun Φ ↦ ?_)
  obtain ⟨_, ⟨⟨⟩⟩⟩ := Φ
  change (Point.ulift.{0, 1} (Scheme.pointSmallEtale (𝟙 (Spec (.of K))))).sheafFiber.map f =
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (𝟙 (Spec (.of K))))).sheafFiber.map g
  rw [← cancel_mono ((sheafFiberUliftIso (Scheme.pointSmallEtale (𝟙 (Spec (.of K))))).hom.app G),
    (sheafFiberUliftIso _).hom.naturality, (sheafFiberUliftIso _).hom.naturality, h]

end WeilConjectures.CurveTrace.Nonreduced
end

end
