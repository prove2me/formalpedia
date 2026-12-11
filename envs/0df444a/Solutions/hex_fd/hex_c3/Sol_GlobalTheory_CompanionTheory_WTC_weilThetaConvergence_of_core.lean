-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WTC.weilThetaConvergence_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T21:00:05.179619+00:00
-- url     : https://prove2.me/submissions/d53b4b08-e1d7-4c18-896e-21938d8fbfcf

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaConvergenceOfSiegelSetStatement
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_23.hex_85.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilThetaConvergence_WeilThetaConvergenceOfSiegelSet
import Theorems.hex_00.hex_f1.Thm_GlobalTheory_T_theta_convergence_of_siegel_set
import Theorems.hex_37.hex_41.Thm_PositivityTheory_ThKR_siegel_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WTC
namespace GlobalTheory.CompanionTheory.WTC
theorem _root_.solution (h : PositivityTheory.ThKR.SiegelCore) : GlobalTheory.Published.WeilThetaConvergence :=
  GlobalTheory.T.theta_convergence_of_siegel_set (PositivityTheory.ThKR.siegel_of_core h)
end GlobalTheory.CompanionTheory.WTC
