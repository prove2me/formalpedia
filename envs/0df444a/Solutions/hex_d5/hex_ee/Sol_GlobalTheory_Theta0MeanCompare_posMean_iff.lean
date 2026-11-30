-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.posMean_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:24:07.478242+00:00
-- url     : https://prove2.me/submissions/10e29b6a-d288-44fc-aaf4-3c3bd1f6d6be

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_25.hex_79.Thm_GlobalTheory_Theta0MeanCompare_bound_eq
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_Theta0MeanCompare_meanPosLog_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Theta0MeanCompare
theorem _root_.solution : (∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMean C D) ↔ ExplicitPosMean := by
  constructor
  · rintro ⟨C, -, h⟩
    refine ⟨C, fun D cc δ M _ t hS => ?_⟩
    rw [← meanPosLog_eq]
    exact h D cc δ M t hS
  · rintro ⟨C, h⟩
    refine ⟨max C 0, le_max_right _ _, fun D cc δ M _ t hS => ?_⟩
    have a := h D cc δ M t hS
    have := le_max_left C 0
    rw [meanPosLog_eq, bound_eq]
    linarith
end GlobalTheory.Theta0MeanCompare
