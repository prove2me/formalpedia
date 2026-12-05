-- Prove2me | solution 1 for WeilConjectures.Etale.exists_common_finite_chart_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:54.41882+00:00
-- url     : https://prove2.me/submissions/892ef985-7778-48e8-978f-4847cb6a81b0

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_common_finite_chart_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

open WeilConjectures.TraceFormula.Glue (isPullback_toImage_of_section)

set_option backward.isDefEq.respectTransparency.types false in

/-- Two finite models of an affine chart have a common finite refinement -/
theorem _root_.solution {K B : Type} [Field K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] {X P Q : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (j : X ⟶ P) [IsOpenImmersion j] (k : X ⟶ Q) [IsOpenImmersion k]
    (p : P ⟶ Spec (.of B)) [IsFinite p] (q : Q ⟶ Spec (.of B)) [IsFinite q]
    (h : j ≫ p = k ≫ q) :
    ∃ (T : Scheme.{0}) (i : X ⟶ T) (a : T ⟶ P) (b : T ⟶ Q),
      IsOpenImmersion i ∧ IsFinite a ∧ IsFinite b ∧
      a ≫ p = b ≫ q ∧ LocallyProjective K (a ≫ p) ∧
      IsPullback i (𝟙 X) a j ∧ IsPullback i (𝟙 X) b k := by
  let graph := pullback.lift j k h
  have hfst : graph ≫ pullback.fst p q = j := pullback.lift_fst _ _ _
  have hsnd : graph ≫ pullback.snd p q = k := pullback.lift_snd _ _ _
  have hfiniteFst : IsFinite (pullback.fst p q) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have hfiniteSnd : IsFinite (pullback.snd p q) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have hImmersion : IsImmersion graph := by
    have : IsImmersion (graph ≫ pullback.fst p q) := by rw [hfst]; infer_instance
    exact IsImmersion.of_comp graph (pullback.fst p q)
  let a := graph.imageι ≫ pullback.fst p q
  let b := graph.imageι ≫ pullback.snd p q
  have ha : IsFinite a := inferInstance
  have hb : IsFinite b := inferInstance
  have hab : a ≫ p = b ≫ q := by
    change (graph.imageι ≫ pullback.fst p q) ≫ p = (graph.imageι ≫ pullback.snd p q) ≫ q
    simp only [Category.assoc, pullback.condition]
  exact ⟨graph.image, graph.toImage, a, b, inferInstance, ha, hb, hab,
    locallyProjective_of_finite_spec K B (a ≫ p),
    isPullback_toImage_of_section graph (pullback.fst p q) j hfst,
    isPullback_toImage_of_section graph (pullback.snd p q) k hsnd⟩

end WeilConjectures.Etale
end

end
