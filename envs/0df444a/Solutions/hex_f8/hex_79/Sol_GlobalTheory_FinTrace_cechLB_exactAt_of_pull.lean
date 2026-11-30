-- Prove2me | solution 1 for GlobalTheory.FinTrace.cechLB_exactAt_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:02:19.832207+00:00
-- url     : https://prove2.me/submissions/fea16e35-98be-40f8-81ba-70d7f4a931cf

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_FinTrace_exactAt_of_isIso_comp
import Theorems.hex_3d.hex_da.Thm_GlobalTheory_FinTrace_pullCube_trCube
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
namespace GlobalTheory.FinTrace
theorem _root_.solution (r : ℕ) (hr : ∀ V : Y.Opens, IsAffineOpen V → FinFree (f.app V).hom →
      Nontrivial Γ(Y, V) → (letI := (f.app V).hom.toAlgebra; Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) = r)
    (hu : IsUnit (r : R)) (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) (n : ℕ)
    (h : (cechLB (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i)).ExactAt n) : (cechLB q L D).ExactAt n := by
  haveI : IsIso ((cechFunctor κ R).map (pullCube f q L D) ≫ (cechFunctor κ R).map (trCube f q L D)) := by
    rw [← Functor.map_comp, pullCube_trCube f q r hr hu]
    infer_instance
  exact exactAt_of_isIso_comp ((cechFunctor κ R).map (pullCube f q L D))
    ((cechFunctor κ R).map (trCube f q L D)) h
end GlobalTheory.FinTrace
