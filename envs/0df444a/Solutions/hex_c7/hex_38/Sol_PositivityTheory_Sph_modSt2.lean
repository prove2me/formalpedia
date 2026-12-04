-- Prove2me | solution 1 for PositivityTheory.Sph.modSt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:13:14.226007+00:00
-- url     : https://prove2.me/submissions/82fd722c-c0c7-4833-aafc-f63d0abafc51

import Definitions.hex_d2.hex_5a.Def_Development_WeilBound_ThetaLifts_SphericalLattices_RelIndexTransport
import Definitions.hex_30.hex_ea.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocMod
import Definitions.hex_2c.hex_d2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFrameLag
import Definitions.hex_29.hex_84.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ModSt2
import Theorems.hex_ae.hex_e7.Thm_PositivityTheory_Sph_M2_chart
import Theorems.hex_2f.hex_be.Thm_PositivityTheory_Sph_M2_locMod
import Theorems.hex_00.hex_2a.Thm_PositivityTheory_Sph_M2_modSt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Sph
namespace PositivityTheory.Sph
theorem _root_.solution : ModSt := M2.modSt_of M2.chart M2.locMod
end PositivityTheory.Sph
