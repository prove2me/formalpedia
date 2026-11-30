-- Prove2me | solution 1 for GlobalTheory.T.weight_vectors_span_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:14.32144+00:00
-- url     : https://prove2.me/submissions/13eea54b-4238-4a1b-8074-faf09ade3b4d

import Mathlib
import Definitions.hex_31.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorsSpanDense
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_bb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorsSpanDenseStatement
import Theorems.hex_03.hex_e5.Thm_GlobalTheory_CompanionTheory_RgDsHilb_stepWtSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgDs.Hilb.StepWtSpan := by
  first | exact @GlobalTheory.CompanionTheory.RgDsHilb.stepWtSpan | exact GlobalTheory.CompanionTheory.RgDsHilb.stepWtSpan | (intros; apply GlobalTheory.CompanionTheory.RgDsHilb.stepWtSpan <;> assumption)
end _root_.GlobalTheory.T
