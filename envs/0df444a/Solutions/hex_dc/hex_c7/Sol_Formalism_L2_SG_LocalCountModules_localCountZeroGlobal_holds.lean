-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.localCountZeroGlobal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:32:23.63217+00:00
-- url     : https://prove2.me/submissions/4e8652ef-8519-443c-a831-1527f3d5b16e

import Mathlib
import Definitions.hex_fe.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_ThetaLocalCount_LocCnt0GOfTheta
import Definitions.hex_b3.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_ThetaMbe0True
import Definitions.hex_c5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroGlobalHolds
import Theorems.hex_90.hex_44.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0GWork_locCnt0G_of_theta
import Theorems.hex_e9.hex_09.Thm_Formalism_L2_SG_LocalCountModules_thetaMbe0_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules
namespace Formalism.L2.SG.LocalCountModules
theorem _root_.solution : Formalism.L2.SG.LocalCountModules.LocCnt0G.LocCnt0G :=
  Formalism.L2.SG.LocalCountModules.LocCnt0GWork.locCnt0G_of_theta (by intro F _ _ _ E _ _ _ _ M _ r n; exact thetaMbe0_true M r n)
end Formalism.L2.SG.LocalCountModules
