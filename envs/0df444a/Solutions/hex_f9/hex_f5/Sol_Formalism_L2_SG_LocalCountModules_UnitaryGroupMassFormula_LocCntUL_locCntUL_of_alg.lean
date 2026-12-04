-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.locCntUL_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:22:27.925066+00:00
-- url     : https://prove2.me/submissions/49692496-b9c8-424b-8d0e-75a1b14b0c7e

import Definitions.hex_b6.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_Partial
import Definitions.hex_fb.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_ThetaMbeUFalseOfAlg
import Definitions.hex_c3.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_PartialA
import Theorems.hex_0d.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_thetaMbeU_false_of_alg
import Theorems.hex_9f.hex_bf.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_locCntUL_of__d4a3fc837e8b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
theorem _root_.solution (h : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.AlgAll) : Formalism.L2.SG.LocalCountModules.LocCntUL.LocCntUL :=
  locCntUL_of' (fun _ _ _ _ _ _ _ _ _ M _ r n => Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.thetaMbeU_false_of_alg h M r n)
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
