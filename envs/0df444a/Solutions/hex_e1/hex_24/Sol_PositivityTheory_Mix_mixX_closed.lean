-- Prove2me | solution 1 for PositivityTheory.Mix.mixX_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:10:46.519853+00:00
-- url     : https://prove2.me/submissions/ee9436c3-8388-4da8-8d75-0ab250c98f05

import Definitions.hex_6b.hex_b7.Def_Development_WeilBound_ThetaLifts_CTKernel
import Definitions.hex_82.hex_0c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlaneFirstVariable
import Definitions.hex_74.hex_5a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixXClosed
import Theorems.hex_07.hex_27.Thm_GlobalTheory_ThKMixX_mixed_model_plane_X_m


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Mix
theorem _root_.solution : PositivityTheory.ThKG.MixX := GlobalTheory.ThKMixX.mixed_model_plane_X_m
end PositivityTheory.Mix
