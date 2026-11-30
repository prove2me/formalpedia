-- Prove2me | solution 1 for GlobalTheory.TupleGlue.exists_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:06.253536+00:00
-- url     : https://prove2.me/submissions/0acca58b-c0e1-4d3b-947f-ec5c8efcd9ca

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuples
import Theorems.hex_00.hex_a7.Thm_GlobalTheory_TupleGlue_exists_unit_mul
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.TupleGlue
variable {X : Scheme.{0}} {N : X.Opens} {J : Type}
private theorem cover_res {U : X.Opens} (e : N ≤ U) (v : J → Γ(X, U))
    (hv : U ≤ ⨆ i, X.basicOpen (v i)) : N ≤ ⨆ i, X.basicOpen (resG X e (v i)) := by
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hv (e hx))
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨i, ?_⟩
  erw [Scheme.basicOpen_res]
  exact ⟨hx, hi⟩
end GlobalTheory.TupleGlue
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.TupleGlue
variable {X : Scheme.{0}} {N : X.Opens} {J : Type}
namespace GlobalTheory.TupleGlue
theorem _root_.solution : ∀ (X : Scheme.{0}) (A J : Type) (V : A → X.Opens) (t : ∀ a, J → Γ(X, V a)), (∀ a, V a ≤ ⨆ i, X.basicOpen (t a i)) → (∀ a a' i j, resG X (inf_le_left : V a ⊓ V a' ≤ V a) (t a i) * resG X (inf_le_right : V a ⊓ V a' ≤ V a') (t a' j) = resG X (inf_le_left : V a ⊓ V a' ≤ V a) (t a j) * resG X (inf_le_right : V a ⊓ V a' ≤ V a') (t a' i)) → ∃ (g : ∀ a a', Γ(X, V a ⊓ V a')ˣ) (T : J → LB.Sec (⟨A, V, g⟩ : LB X)), ∀ i a, (T i).f a = t a i := by
  intro X A J V t hV h
  choose g hg using fun a a' => exists_unit_mul
    (fun i => resG X (inf_le_left : V a ⊓ V a' ≤ V a) (t a i))
    (fun i => resG X (inf_le_right : V a ⊓ V a' ≤ V a') (t a' i))
    (cover_res _ _ (hV a)) (cover_res _ _ (hV a')) (h a a')
  exact ⟨g, fun i => ⟨fun a => t a i, fun a a' => hg a a' i⟩, fun _ _ => rfl⟩
end GlobalTheory.TupleGlue
