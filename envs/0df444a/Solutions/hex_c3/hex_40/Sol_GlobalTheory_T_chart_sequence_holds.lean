-- Prove2me | solution 1 for GlobalTheory.T.chart_sequence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:21:16.817202+00:00
-- url     : https://prove2.me/submissions/7ec33caf-61f0-4b96-8d8d-e97eaa778f07

import Mathlib
import Definitions.hex_d9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHolds
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Theorems.hex_07.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_HT_FinrankDualChartSequence_chartSequence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ChartSequence := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence | exact GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence <;> assumption)
end _root_.GlobalTheory.T
