-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.locCnt0L_of_stepPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:48.681907+00:00
-- url     : https://prove2.me/submissions/83ef0090-257b-445a-8e2e-8cc673ebd84a

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Definitions.hex_8d.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_ThetaPMem
import Definitions.hex_31.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgTop
import Theorems.hex_17.hex_42.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_locCnt0L_of_pair
import Theorems.hex_90.hex_2e.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_stepInj
import Theorems.hex_76.hex_f0.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_stepAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (h : StepPair) : Formalism.L2.SG.LocalCountModules.LocCnt0L.LocCnt0L :=
  locCnt0L_of_pair h stepInj Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.stepAdj
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
