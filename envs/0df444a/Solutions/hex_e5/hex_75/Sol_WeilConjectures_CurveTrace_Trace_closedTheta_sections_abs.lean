-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedTheta_sections_abs
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:07:04.204364+00:00
-- url     : https://prove2.me/submissions/8339344b-b853-423a-a893-db88a6d94efa

import Mathlib
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Theorems.hex_53.hex_1c.Thm_WeilConjectures_CurveTrace_Trace_sections_bcLambda_complex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedTheta_sections_abs`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

set_option maxHeartbeats 400000 in

/-- The strict Frobenius of a finite pushforward, on global sections -/
theorem _root_.solution (K : CochainComplex.Plus (Sheaves Y' n))
    (φ : (coefficientPullback n σ').mapCochainComplexPlus.obj K ⟶ K) :
    strictPullbackMap (nativeSections Y n) (coefficientPullback n σ) (nativeSections Y n)
        (nativeSectionsPullbackIso n σ).hom
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K) _ _ (Iso.refl _)
        (bcPlus n g σ σ' hσ K ≫ (CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.map φ) ≫
      (pushedSectionsPlusIso n g K).hom =
    (pushedSectionsPlusIso n g K).hom ≫
      strictPullbackMap (nativeSections Y' n) (coefficientPullback n σ') (nativeSections Y' n)
        (nativeSectionsPullbackIso n σ').hom K _ _ (Iso.refl _) φ := by
  apply ObjectProperty.hom_ext
  ext q : 1
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, strictPullbackMap,
    mapComplexComp_refl_inv, ObjectProperty.homMk, Iso.refl_hom, bcPlus,
    pushedSectionsPlusIso, ObjectProperty.isoMk_hom, HomologicalComplex.Hom.isoOfComponents_hom_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f, Iso.app_hom,
    ObjectProperty.FullSubcategory.id_hom, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  exact WeilConjectures.CurveTrace.Trace.sections_bcLambda_complex n g σ σ' hσ K φ q

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)

variable {Z U : Scheme.{0}}
  (iZ : Z ⟶ U)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (iZ : Z ⟶ U)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]
  (hσ : σZ ≫ ib = ib ≫ σ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
