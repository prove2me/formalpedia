-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmoothVolume_equiv_8a408da1c8d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:56.169732+00:00
-- url     : https://prove2.me/submissions/29c65043-4b6c-41ff-8b10-35625c043d2f

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace IsSmoothVolume
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] (A : FinHolAtlas e X)
    (dV : Measure X) :
    IsSmoothVolume A dV ↔ @IndefiniteRowSideFullHecke.HilbertSamuel.IsSmoothVolume e X _ (chartedSpaceOfAtlas A) _ dV := by
  unfold IsSmoothVolume IndefiniteRowSideFullHecke.HilbertSamuel.IsSmoothVolume
  refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := hc
    obtain ⟨ν, h1, h2, h3⟩ := h j
    exact ⟨ν, h1, h2, fun S hS hsub ↦ by
      rw [h3 S hS hsub, (A.chart j).image_eq_target_inter_inv_preimage hsub]⟩
  · obtain ⟨ν, h1, h2, h3⟩ := h (A.chart j) ⟨j, rfl⟩
    exact ⟨ν, h1, h2, fun S hS hsub ↦ by
      rw [h3 S hS hsub, (A.chart j).image_eq_target_inter_inv_preimage hsub]⟩
end IsSmoothVolume
end GroundTheory.Heights₂.Heights.HilbertSamuel
