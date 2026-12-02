-- Prove2me | solution 1 for PositivityTheory.HtPt.Ge.chart_sequence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:17:39.23148+00:00
-- url     : https://prove2.me/submissions/2b84ac8d-6c34-4c03-bfbe-ff97ce2bbe00

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_b4.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChartFin
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Definitions.hex_79.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RedOmHTBc
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_0a.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdSplit
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f5.hex_fc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinrankDualEqOfProjective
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
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
theorem solution : ChartSequence := by
  first
  | exact GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence
  | (intros; exact GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence)
  | (apply GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence <;> first | assumption | infer_instance)
