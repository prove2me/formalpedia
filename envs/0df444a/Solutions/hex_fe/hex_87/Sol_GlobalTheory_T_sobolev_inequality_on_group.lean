-- Prove2me | solution 1 for GlobalTheory.T.sobolev_inequality_on_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:21.26014+00:00
-- url     : https://prove2.me/submissions/9f4a3caf-ed28-4e93-8db6-515bff6a5738

import Mathlib
import Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroup
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroupStatement
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_CompanionTheory_SobGL_sobG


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
theorem _root_.solution : PositivityTheory.RgBcC.SobG := by
  first | exact @GlobalTheory.CompanionTheory.SobGL.sobG | exact GlobalTheory.CompanionTheory.SobGL.sobG | (intros; apply GlobalTheory.CompanionTheory.SobGL.sobG <;> assumption)
end _root_.GlobalTheory.T
