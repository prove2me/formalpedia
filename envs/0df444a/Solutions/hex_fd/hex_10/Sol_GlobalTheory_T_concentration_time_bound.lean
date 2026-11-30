-- Prove2me | solution 1 for GlobalTheory.T.concentration_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:51.950578+00:00
-- url     : https://prove2.me/submissions/a9eee1c9-72be-450c-a2c9-dd519b48f81b

import Mathlib
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_56.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBoundStatement
import Theorems.hex_52.hex_e0.Thm_GlobalTheory_CompanionTheory_FcConcT_concT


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.ConcT := by
  first | exact @GlobalTheory.CompanionTheory.FcConcT.concT | exact GlobalTheory.CompanionTheory.FcConcT.concT | (intros; apply GlobalTheory.CompanionTheory.FcConcT.concT <;> assumption)
end _root_.GlobalTheory.T
