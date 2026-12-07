-- Prove2me | solution 1 for GlobalTheory.T.convergence_composition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:17.878096+00:00
-- url     : https://prove2.me/submissions/e31fd1bd-3d1d-42db-bf8a-3be488ccc2b8

import Mathlib
import Definitions.hex_0f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceComposition
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_76.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceCompositionStatement
import Theorems.hex_ca.hex_62.Thm_GlobalTheory_CompanionTheory_EGlue_convComp_proved
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.ConvComp := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.convComp_proved | exact GlobalTheory.CompanionTheory.EGlue.convComp_proved | (intros; apply GlobalTheory.CompanionTheory.EGlue.convComp_proved <;> assumption)
end _root_.GlobalTheory.T
