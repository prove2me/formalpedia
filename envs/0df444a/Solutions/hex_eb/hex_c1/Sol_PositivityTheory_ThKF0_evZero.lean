-- Prove2me | solution 1 for PositivityTheory.ThKF0.evZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:50:36.820274+00:00
-- url     : https://prove2.me/submissions/af29113d-3503-4f02-969d-3358a903bf27

import Definitions.hex_f0.hex_fd.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvCone
import Definitions.hex_e7.hex_c8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelSkewPlane
import Definitions.hex_45.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvZero
import Theorems.hex_f4.hex_a6.Thm_PositivityTheory_ThKF0_evZero_of_adapted
import Theorems.hex_86.hex_5c.Thm_PositivityTheory_ThKF0_exists_adapted_model_evaluation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.ThKF0
theorem _root_.solution : GlobalTheory.ThK.EvZero := PositivityTheory.ThKF0.evZero_of_adapted PositivityTheory.ThKF0.exists_adapted_model_evaluation
end PositivityTheory.ThKF0
