-- Prove2me | solution 1 for GlobalTheory.T.topological_infimum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:41.637692+00:00
-- url     : https://prove2.me/submissions/0ac40a59-d525-48c9-b8f0-48f8456d3cbd

import Mathlib
import Definitions.hex_25.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopologicalInfimum
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopologicalInfimumStatement
import Theorems.hex_f6.hex_5d.Thm_GlobalTheory_CompanionTheory_EGlue_Gl0_topInf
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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.TopInf := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.Gl0.topInf | exact GlobalTheory.CompanionTheory.EGlue.Gl0.topInf | (intros; apply GlobalTheory.CompanionTheory.EGlue.Gl0.topInf <;> assumption)
end _root_.GlobalTheory.T
