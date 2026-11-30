-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.meanLog_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:47:41.319739+00:00
-- url     : https://prove2.me/submissions/5b9c742c-ea6e-434b-8e53-02947a5728d6

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart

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
theorem _root_.solution (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (Λ : AddSubgroup ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : SignedLogMeans.meanLog M Λ t = AbsoluteLogMeanBounds.meanLog Λ M t := by
  unfold SignedLogMeans.meanLog AbsoluteLogMeanBounds.meanLog AbsoluteLogMeanBounds.mean SignedLogMeans.conjNormSq AbsoluteLogMeanBounds.th0NormSq
  congr!
end GlobalTheory.Theta0MeanCompare
