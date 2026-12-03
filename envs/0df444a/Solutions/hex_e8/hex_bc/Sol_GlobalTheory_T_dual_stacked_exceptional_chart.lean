-- Prove2me | solution 1 for GlobalTheory.T.dual_stacked_exceptional_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:36:12.256152+00:00
-- url     : https://prove2.me/submissions/aa3c610c-a52c-4780-be52-196251ee8ae8

import Mathlib
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_7d.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChartStatement
import Theorems.hex_f3.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_dualStackedExcChart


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.DualStackedExcChart.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.dualStackedExcChart | exact GlobalTheory.CompanionTheory.Ar.Giv.dualStackedExcChart | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.dualStackedExcChart <;> assumption)
end _root_.GlobalTheory.T
