-- Prove2me | Theorems.hex_03.hex_a4.Thm_Formalism_L2_SG_NGPin_locRootHaar_holds
-- name    : Formalism.L2.SG.NGPin.locRootHaar_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:15.286434+00:00
-- url     : https://prove2.me/theorems/03a4f9f0-72f7-5993-a9c6-c88efe930084
-- title:
--   NGPin: loc Root Haar holds
-- statement:
--   The NGPin construction uses the loc Root Haar holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGPinLoc.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGPinLoc.lean#L8-L9

import Mathlib
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin

theorem Formalism.L2.SG.NGPin.locRootHaar_holds : LocRootHaar := by sorry
