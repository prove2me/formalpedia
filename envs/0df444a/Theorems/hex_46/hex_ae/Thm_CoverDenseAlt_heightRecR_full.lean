-- Prove2me | Theorems.hex_46.hex_ae.Thm_CoverDenseAlt_heightRecR_full
-- name    : CoverDenseAlt.heightRecR_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:58:02.534578+00:00
-- url     : https://prove2.me/theorems/46aeb8b3-1b5f-50de-9b07-a16d44d1ea0c
-- title:
--   Cover Dense Alt: height Rec R full
-- statement:
--   The Cover Dense Alt construction uses the height Rec R full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/HeightRecRFull.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/HeightRecRFull.lean#L8-L22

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

theorem CoverDenseAlt.heightRecR_full : HeightRecR.Statement := by sorry
