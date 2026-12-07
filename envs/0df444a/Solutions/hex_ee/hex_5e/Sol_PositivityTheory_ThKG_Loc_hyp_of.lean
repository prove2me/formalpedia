-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.hyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:37.603993+00:00
-- url     : https://prove2.me/submissions/0b18c4fa-2a19-498b-a290-a281df8507f7

import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_bd.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolDense
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Definitions.hex_a9.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ActsEx
import Definitions.hex_11.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_HypOf
import Theorems.hex_24.hex_17.Thm_GlobalTheory_ThK_Dbl_leviEx
import Theorems.hex_2c.hex_94.Thm_GlobalTheory_ThK_Dbl_polDense
import Theorems.hex_ac.hex_70.Thm_PositivityTheory_ThKF0_actsEx
import Theorems.hex_d6.hex_f1.Thm_PositivityTheory_ThKF_I_left
import Theorems.hex_5a.hex_2c.Thm_PositivityTheory_ThKF_injPure_of
import Theorems.hex_96.hex_25.Thm_PositivityTheory_ThKF_kills0_of
import Theorems.hex_22.hex_0a.Thm_PositivityTheory_ThKF_unimodularity_holds
import Theorems.hex_97.hex_7b.Thm_PositivityTheory_ThKG_Tow_leviEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open GlobalTheory.ThK PositivityTheory.ThKF
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (hT : ThetaBasic) (hW : WeilConv) (hS : SoCont) (hD : KDecay) (hC : KCoinv) (hK : Kills) (hO : ArchOp) (hL : ArchLie)
    (hU : ArchUniq) (hE : SplitEx) (hI : SplitInv2) (h0 : EvZero) (hF : FacNe) : Hyp :=
  ⟨PositivityTheory.ThKF0.actsEx, hW, hS, hD, hC, hK, kills0_of hT hW hC hK, hO, hL, hU,
    injPure_of hO hL hU PositivityTheory.ThKF0.actsEx hW hS hD hC hK (kills0_of hT hW hC hK), hE, hI, PositivityTheory.ThKG.Tow.leviEx, h0,
    GlobalTheory.ThK.Dbl.polDense, hF, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hΦ g => I_left unimodularity_holds hT hp hΦ g⟩
end PositivityTheory.ThKG.Loc
