-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_level_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:53.773276+00:00
-- url     : https://prove2.me/submissions/b1cbfea3-756a-47f4-aa12-ff66c40f62dd

import Mathlib
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacterStatement
import Theorems.hex_a6.hex_00.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_lift_local_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.R.B0 → Ad3.R.AutomorphicLevelEquivariance := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.lift_local_invariance | exact GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.lift_local_invariance | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.lift_local_invariance <;> assumption)
end _root_.GlobalTheory.T
