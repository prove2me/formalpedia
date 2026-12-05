-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.finite_lift_geometric_point
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:32.632648+00:00
-- url     : https://prove2.me/submissions/0d77950f-b3ea-4f34-9c43-aa02537f0c57

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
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
# Solution of `WeilConjectures.CurveTrace.Nonreduced.finite_lift_geometric_point`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Geometric points lift along finite morphisms -/
theorem _root_.solution
    {Y Z : Scheme.{0}} (a : Z ⟶ Y) [IsFinite a]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (h : s default ∈ Set.range a) :
    ∃ t : Spec (.of Ω) ⟶ Z, t ≫ a = s := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := s) z default hz
  let g := pullback.snd a s
  have : IsFinite g := inferInstance
  have : JacobsonSpace ↥(pullback a s) := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := ↥(pullback a s)))
    ⟨w, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  let t := pointOfClosedPoint g x hx
  have ht : t ≫ g = 𝟙 _ := pointOfClosedPoint_comp g x hx
  refine ⟨t ≫ pullback.fst a s, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp]

end WeilConjectures.CurveTrace.Nonreduced
end

end
