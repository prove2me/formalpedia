-- Prove2me | solution 2 for GlobalTheory.T.action_unipotent_radical_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:40.153987+00:00
-- url     : https://prove2.me/submissions/4e718e5c-fb3b-4ca7-980c-0abda0491501

import Mathlib
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalReal
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_4e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalRealStatement
import Theorems.hex_46.hex_cc.Thm_GlobalTheory_CompanionTheory_PairBridge_actUU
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
theorem _root_.solution : PositivityTheory.RgBcC.RealD.ActUU := by
  first | exact @GlobalTheory.CompanionTheory.PairBridge.actUU | exact GlobalTheory.CompanionTheory.PairBridge.actUU | (intros; apply GlobalTheory.CompanionTheory.PairBridge.actUU <;> assumption)
end _root_.GlobalTheory.T
