-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.modSide0G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:34:05.375535+00:00
-- url     : https://prove2.me/submissions/db4babb3-e260-4d1f-853e-c6437c0a52be

import Definitions.hex_e1.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfSplitMode
import Definitions.hex_c5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroGlobalHolds
import Definitions.hex_0f.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUG
import Definitions.hex_ee.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralClosureRankAndResidueTrdegLe
import Theorems.hex_dc.hex_c7.Thm_Formalism_L2_SG_LocalCountModules_localCountZeroGlobal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution : ModSide0G := Formalism.L2.SG.LocalCountModules.localCountZeroGlobal_holds
end Formalism.L2.SG.LsDatumA
