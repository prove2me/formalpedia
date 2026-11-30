-- Prove2me | solution 1 for GlobalTheory.T.injective_unipotent_of_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:56:54.31716+00:00
-- url     : https://prove2.me/submissions/83b01148-73ae-47dc-9d84-ccb675bab536

import Mathlib
import Definitions.hex_79.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestriction
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_e1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestrictionStatement
import Theorems.hex_a2.hex_08.Thm_GlobalTheory_CompanionTheory_LvChain_injUU_of_injRL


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
theorem _root_.solution : PositivityTheory.RgBcC.RealD.InjRL → PositivityTheory.RgBcC.RealD.InjUU := by
  first | exact @GlobalTheory.CompanionTheory.LvChain.injUU_of_injRL | exact GlobalTheory.CompanionTheory.LvChain.injUU_of_injRL | (intros; apply GlobalTheory.CompanionTheory.LvChain.injUU_of_injRL <;> assumption)
end _root_.GlobalTheory.T
