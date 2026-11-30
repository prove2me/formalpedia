-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.theta0Mean_of_th0Mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:32:02.568385+00:00
-- url     : https://prove2.me/submissions/f3505db5-a17c-47ca-bd48-6de5a5151fdd

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_Theta0MeanCompare_explicitPosMean_of_positivePart
import Theorems.hex_81.hex_d6.Thm_GlobalTheory_Theta0MeanCompare_theta0Mean_iff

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
theorem _root_.solution (h : AbsoluteLogMeanBounds.ThetaNullMean) (hp : AbsoluteLogMeanBounds.PositivePart) : SignedLogMeans.Theta0Mean :=
  theta0Mean_iff.mpr ⟨h, explicitPosMean_of_positivePart hp⟩
end GlobalTheory.Theta0MeanCompare
