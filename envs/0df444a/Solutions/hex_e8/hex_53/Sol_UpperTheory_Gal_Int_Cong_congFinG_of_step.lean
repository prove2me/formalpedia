-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.congFinG_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T05:56:28.191043+00:00
-- url     : https://prove2.me/submissions/037ef8df-d3ae-411e-bb72-30b55b157298

import Definitions.hex_8b.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_NotApartOfOverPair
import Definitions.hex_4c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsEllType
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
import Definitions.hex_b5.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_CongFinOddOfLvLac
import Theorems.hex_eb.hex_ed.Thm_GlobalTheory_Cong_finU_holds
import Theorems.hex_00.hex_7e.Thm_UpperTheory_Gal_Int_Cong_congUWG_of
import Theorems.hex_c1.hex_6c.Thm_UpperTheory_Gal_Int_Cong_dGen_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution (H : StepSt) : CongFinG := congUWG_of H finU_holds DGen dGen_ne_zero
end UpperTheory.Gal.Int.Cong
