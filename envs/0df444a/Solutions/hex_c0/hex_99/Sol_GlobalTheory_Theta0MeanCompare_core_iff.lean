-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.core_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:45:11.616384+00:00
-- url     : https://prove2.me/submissions/6a973133-f71b-4f3e-a3d0-2a9ac39c7f73

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_a4.hex_80.Thm_GlobalTheory_Theta0MeanCompare_signedMean_iff
import Theorems.hex_19.hex_9a.Thm_GlobalTheory_Theta0MeanCompare_absoluteMean_iff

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
theorem _root_.solution :
    (SignedLogMeans.Theta0SignedMean ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMeanLeC C D) ↔ AbsoluteLogMeanBounds.ThetaNullMean := by
  unfold SignedLogMeans.Theta0SignedMean AbsoluteLogMeanBounds.ThetaNullMean
  rw [← signedMean_iff, ← absoluteMean_iff]
  tauto
end GlobalTheory.Theta0MeanCompare
