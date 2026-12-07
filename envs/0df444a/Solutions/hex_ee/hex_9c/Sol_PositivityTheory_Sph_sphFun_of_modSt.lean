-- Prove2me | solution 1 for PositivityTheory.Sph.sphFun_of_modSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:11:50.939032+00:00
-- url     : https://prove2.me/submissions/d6c5ae5b-db57-461f-89af-245a78d87ef8

import Definitions.hex_e7.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
import Definitions.hex_b4.hex_64.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Definitions.hex_af.hex_77.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
import Definitions.hex_ba.hex_c9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunEvInv
import Definitions.hex_8d.hex_dc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
import Definitions.hex_26.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunFin
import Definitions.hex_a4.hex_c4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_InvMemKgKCart2
import Definitions.hex_06.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunTop
import Theorems.hex_4d.hex_04.Thm_PositivityTheory_Sph_FunSieg_siegSt
import Theorems.hex_f4.hex_f4.Thm_PositivityTheory_Sph_avgSt
import Theorems.hex_39.hex_5e.Thm_PositivityTheory_Sph_cartanSt2
import Theorems.hex_c4.hex_4f.Thm_PositivityTheory_Sph_charSt
import Theorems.hex_e5.hex_3f.Thm_PositivityTheory_Sph_countSt
import Theorems.hex_fe.hex_87.Thm_PositivityTheory_Sph_evInvSt
import Theorems.hex_b4.hex_12.Thm_PositivityTheory_Sph_finSt
import Theorems.hex_2f.hex_c9.Thm_PositivityTheory_Sph_pInvSt
import Theorems.hex_e2.hex_02.Thm_PositivityTheory_Sph_siegSt
import Theorems.hex_a8.hex_6e.Thm_PositivityTheory_Sph_sphFun_of
import Theorems.hex_16.hex_20.Thm_PositivityTheory_Sph_unitLiftSt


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
theorem _root_.solution (hM : ModSt) : SphFun :=
  sphFun_of countSt avgSt pInvSt unitLiftSt charSt evInvSt siegSt hM cartanSt2 finSt
end PositivityTheory.Sph
