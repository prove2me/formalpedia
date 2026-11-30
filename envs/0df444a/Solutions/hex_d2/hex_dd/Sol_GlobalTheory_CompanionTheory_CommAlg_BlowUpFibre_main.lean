-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:42.82614+00:00
-- url     : https://prove2.me/submissions/83fdafea-9ffd-47ea-90b6-16067b2db534

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_3b.hex_b1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSBlowupfibre
import Definitions.hex_44.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlowUpFibreSemilocal
import Theorems.hex_65.hex_d2.Thm_PositivityTheory_Xgn_t_s_blowupfibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre
namespace GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpFibreSemilocal.Statement.{0} :=
  PositivityTheory.Xgn.t_s_blowupfibre
end GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre
