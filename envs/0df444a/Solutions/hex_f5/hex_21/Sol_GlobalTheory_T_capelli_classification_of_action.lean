-- Prove2me | solution 1 for GlobalTheory.T.capelli_classification_of_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:07:25.734497+00:00
-- url     : https://prove2.me/submissions/1d696e66-f84d-4579-8859-503156a3cfbb

import Mathlib
import Definitions.hex_a9.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliClassificationOfAction
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaSelfH
import Definitions.hex_ea.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliClassificationOfActionStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_43.hex_d9.Thm_GlobalTheory_CompanionTheory_CapClsA_capCls_of_actUU
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.ActUU → PositivityTheory.RgBcC.RealD.CapCls := by
  first | exact @GlobalTheory.CompanionTheory.CapClsA.capCls_of_actUU | exact GlobalTheory.CompanionTheory.CapClsA.capCls_of_actUU | (intros; apply GlobalTheory.CompanionTheory.CapClsA.capCls_of_actUU <;> assumption)
end _root_.GlobalTheory.T
