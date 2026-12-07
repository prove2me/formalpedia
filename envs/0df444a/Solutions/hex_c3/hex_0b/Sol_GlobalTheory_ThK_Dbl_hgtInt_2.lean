-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.hgtInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:34.474968+00:00
-- url     : https://prove2.me/submissions/8b33bcc8-56d0-4cf2-a6bd-905d8dc263a1

import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Definitions.hex_ce.hex_61.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CartanBound2
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Theorems.hex_d8.hex_1c.Thm_GlobalTheory_ThK_Dbl_hgtInt_of
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_ThK_Dbl_stab2Cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution : HgtInt := hgtInt_of stab2Cpt
end GlobalTheory.ThK.Dbl
