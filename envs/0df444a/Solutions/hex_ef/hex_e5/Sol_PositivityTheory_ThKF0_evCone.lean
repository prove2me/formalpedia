-- Prove2me | solution 1 for PositivityTheory.ThKF0.evCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:33.455518+00:00
-- url     : https://prove2.me/submissions/40565669-f38d-4141-a45f-816a54b4fcbb

import Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
import Definitions.hex_87.hex_3a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_SchwartzDq
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_f0.hex_fd.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvCone
import Theorems.hex_22.hex_50.Thm_PositivityTheory_Mix_adelic_estimates_holds
import Theorems.hex_21.hex_7d.Thm_PositivityTheory_ThKF0_evCone_of_adel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.ThKF0
theorem _root_.solution : GlobalTheory.ThK.EvCone := PositivityTheory.ThKF0.evCone_of_adel PositivityTheory.Mix.adelic_estimates_holds
end PositivityTheory.ThKF0
