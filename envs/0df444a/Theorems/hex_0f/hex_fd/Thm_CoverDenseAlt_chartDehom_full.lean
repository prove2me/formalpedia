-- Prove2me | Theorems.hex_0f.hex_fd.Thm_CoverDenseAlt_chartDehom_full
-- name    : CoverDenseAlt.chartDehom_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:44:46.365601+00:00
-- url     : https://prove2.me/theorems/0ffd5793-bc98-4ced-81cc-e0eabcd7657b
-- title:
--   Cover Dense Alt: chart Dehom full
-- statement:
--   The Cover Dense Alt construction uses the chart Dehom full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/HeightRecRFull.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/HeightRecRFull.lean#L24-L25

import Definitions.hex_36.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyFinal
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_51.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_PNefOnFibresRelabel
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CoverDenseAlt
open GroundTheory.Heights₂.Heights

theorem CoverDenseAlt.chartDehom_full : OrbitChartDehom.Statement := by sorry
