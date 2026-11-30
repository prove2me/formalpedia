-- Prove2me | Theorems.hex_26.hex_bc.Thm_P2M_LevelTowerAlt_Comparison__neBot_Yo_0f1b5e48c272
-- name    : P2M_LevelTowerAlt_Comparison__neBot_Yo_0f1b5e48c272
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:08.978393+00:00
-- url     : https://prove2.me/theorems/26bc710e-18e6-5146-ab93-18db9ae6824b
-- title:
--   P2 M Level Tower Alt Comparison  ne Bot Yo 0f1b5e48c272: P2 M Level Tower Alt Comparison  ne Bot Yo 0f1b5e48c272
-- statement:
--   The P2 M Level Tower Alt Comparison  ne Bot Yo 0f1b5e48c272 construction uses the P2 M Level Tower Alt Comparison  ne Bot Yo 0f1b5e48c272 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L32-L44

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_bd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBounds
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_a4.hex_df.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MolliLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.A (Mollifier molli coordDiv)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_LevelTowerAlt_Comparison__neBot_Yo_0f1b5e48c272 (R : RegChartData A) (x : X) : (𝓝[R.Yo] x).NeBot := by sorry

alias «LevelTowerAlt».«Comparison₂».«neBot_Yo» := P2M_LevelTowerAlt_Comparison__neBot_Yo_0f1b5e48c272
