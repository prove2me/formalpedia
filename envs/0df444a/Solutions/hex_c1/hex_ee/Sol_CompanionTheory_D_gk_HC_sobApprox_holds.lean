-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.sobApprox_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:32:48.082588+00:00
-- url     : https://prove2.me/submissions/0322966a-07c4-4f5f-aba5-72ce01012633

import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
import Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Theorems.hex_ed.hex_89.Thm_Formalism_IndefR_Tow_SobPf_Chart_sobChart_holds
import Theorems.hex_10.hex_4e.Thm_Formalism_IndefR_Tow_SobPf_KFin_avgKFin_holds
import Theorems.hex_b8.hex_c9.Thm_Formalism_IndefR_Tow_SobPf_avgKFin_holds
import Theorems.hex_7c.hex_10.Thm_Formalism_IndefR_Tow_SobPf_avgSmooth_of
import Theorems.hex_e6.hex_b4.Thm_Formalism_IndefR_Tow_SobPf_continuity_of_sobolev_chart
import Theorems.hex_2c.hex_16.Thm_Formalism_IndefR_Tow_SobPf_foldBddK_of
import Theorems.hex_87.hex_d4.Thm_Formalism_IndefR_Tow_SobPf_foldCont_holds
import Theorems.hex_b8.hex_ba.Thm_Formalism_IndefR_Tow_SobPf_haarExists_holds
import Theorems.hex_dc.hex_a1.Thm_Formalism_IndefR_Tow_SobPf_polyKernel_holds
import Theorems.hex_c4.hex_39.Thm_Formalism_IndefR_Tow_SobPf_sobApprox_of
import Theorems.hex_b1.hex_47.Thm_Formalism_IndefR_Tow_SobPf_sobChart_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.IndefR.Tow.SobPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CompanionTheory.D.gk.HC
theorem _root_.solution : SobApprox :=
  sobApprox_of haarExists_holds polyKernel_holds (avgSmooth_of sobChart_holds) avgKFin_holds
    (continuity_of_sobolev_chart sobChart_holds foldCont_holds) (foldBddK_of sobChart_holds)
end CompanionTheory.D.gk.HC
