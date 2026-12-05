-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.curve_topologicalKrullDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:48:54.663676+00:00
-- url     : https://prove2.me/submissions/e7dc3b5e-7a7b-47b3-b1ca-fae4314c8724

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Theorems.hex_d9.hex_02.Thm_WeilConjectures_CurveTrace_Nonreduced_topologicalKrullDim_le_one_of_component_le_one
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
# Solution of `WeilConjectures.CurveTrace.Nonreduced.curve_topologicalKrullDim_le_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

namespace WeilConjectures.CurveTrace.Nonreduced

/-- A scheme of relative dimension one over a field has dimension at most one -/
theorem _root_.solution {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1) :
    topologicalKrullDim X ≤ 1 := by
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  have hbase : f ⁻¹' ({s} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  let e : f.fiber s ≃ₜ X :=
    (f.fiberHomeo s).trans ((Homeomorph.setCongr hbase).trans (Homeomorph.Set.univ X))
  rw [← e.isHomeomorph.topologicalKrullDim_eq e]
  exact topologicalKrullDim_le_one_of_component_le_one _ fun C => (hf.2 s C).le

end WeilConjectures.CurveTrace.Nonreduced
end

end
