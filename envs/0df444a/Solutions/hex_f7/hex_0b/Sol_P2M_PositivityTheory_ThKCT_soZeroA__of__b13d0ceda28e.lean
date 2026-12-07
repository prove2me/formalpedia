-- Prove2me | solution 1 for P2M_PositivityTheory_ThKCT_soZeroA__of__b13d0ceda28e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:50:48.18756+00:00
-- url     : https://prove2.me/submissions/d62a16d9-a01d-4ae3-95dd-c6b6f7da112b

import Definitions.hex_65.hex_15.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZero
import Definitions.hex_f5.hex_cd.Def_Development_WeilBound_ThetaLifts_SmallCones_LinExOf
import Definitions.hex_56.hex_e9.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZeroAOf
import Theorems.hex_5c.hex_90.Thm_P2M_PositivityTheory_ThKCT_soZeroA__of_4f4389654a6a
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_ThKCT_linEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKCT
namespace PositivityTheory.ThKCT
theorem _root_.solution (hX : PositivityTheory.ThKG.MixX) (hE : ThetaExp) (hU : EvUniq) : SoZeroA' := soZeroA'_of linEx_of hX hE hU
end PositivityTheory.ThKCT
