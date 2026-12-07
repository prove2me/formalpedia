-- Prove2me | solution 2 for PositivityTheory.jumpWindows.meet_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:18:34.542801+00:00
-- url     : https://prove2.me/submissions/05fe9643-d10d-47a1-8b94-67057a24b6f6

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_8b.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeetOfSteps
import Definitions.hex_ee.hex_71.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MeetOf
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_CompanionTheory_ClosedInvariantMeet_meet_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.jumpWindows
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S2 → MirabolicColumnBlock → G0 → G1 → AlmostEverywhereSpherical → G2a → G2b → G2c → G5 → G5b → FourierInductionSteps → G8 → StandardCharacterExists → WhittakerVanishingImpliesZero → Meet :=
  GlobalTheory.CompanionTheory.ClosedInvariantMeet.meet_of_steps
end PositivityTheory.jumpWindows
