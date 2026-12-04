-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.localCountUnitGlobal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:44:33.338736+00:00
-- url     : https://prove2.me/submissions/b280c0ba-b2de-4054-8ea1-e482434fba45

import Definitions.hex_be.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_LocCntUGHolds
import Definitions.hex_0f.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUG
import Theorems.hex_ca.hex_0d.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_locCntUG_holds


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
theorem _root_.solution : Formalism.L2.SG.LocalCountModules.LocCntUG.LocCntUG := Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.locCntUG_holds
end Formalism.L2.SG.LocalCountModules
