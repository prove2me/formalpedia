-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.exists_valR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:48:36.709145+00:00
-- url     : https://prove2.me/submissions/1520be70-d9fa-44fd-9cd1-cf9bd16ce189

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_Specialise_le_preimage_of_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution (h : Specializes hi ev p b x y) {U : X.Opens} (hU : ⊤ ≤ y ⁻¹ᵁ U) (g : Γ(X, U)) :
    ∃ a s : R, ev s ≠ 0 ∧ valR x U g * i s = i a ∧ valR y U g * ev s = ev a := by
  obtain ⟨ξ, -, rfl, rfl⟩ := h
  have hξ := le_preimage_of_eval hU
  obtain ⟨a, s, hs, e⟩ := LocAt.surj (valR ξ U g)
  refine ⟨a, s, hs, ?_, ?_⟩
  · simpa only [valR_spMap_comp _ ξ U hξ, map_mul, LocAt.emb_algebraMap] using congrArg (LocAt.emb hi ev) e
  · simpa only [valR_spMap_comp _ ξ U hξ, map_mul, LocAt.eval_algebraMap] using congrArg (LocAt.eval ev) e
end Specializes
end GlobalTheory.Specialise
