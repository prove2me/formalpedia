-- Prove2me | Theorems.hex_00.hex_54.Thm_PositivityTheory_Xgp_t_top_flh
-- name    : PositivityTheory.Xgp.t_top_flh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:31:45.576273+00:00
-- url     : https://prove2.me/theorems/0054886e-6413-591f-aaec-11f0bffbb7cd
-- title:
--   Xgp: t top flh
-- statement:
--   The Xgp construction uses the t top flh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XTopFlh.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XTopFlh.lean#L11-L14

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_b1.hex_c0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapOmitV
import Definitions.hex_2e.hex_53.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_FlHeightNonnegDominant
import Definitions.hex_1d.hex_68.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XTopFlh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree

theorem PositivityTheory.Xgp.t_top_flh : FlagHeight := by sorry
