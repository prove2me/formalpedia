-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.pairsStable_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:32.592055+00:00
-- url     : https://prove2.me/submissions/4fb77555-e5bb-4743-b4cf-6e547a731ca7

import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Theorems.hex_91.hex_9a.Thm_GlobalTheory_ThK_Dbl_Prs_comm_theta
import Theorems.hex_20.hex_14.Thm_GlobalTheory_ThK_Dbl_Prs_pairs_lin
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
open Prs
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hS : PositivityTheory.ThKEnd.MatchStab) : PairsStable := fun F E _ _ _ _ _ σ B a a' G X om om' R Rf hm hp hq =>
  ⟨fun _ h _ h' c => pairs_lin hm h h' c, fun y hy h =>
    hS F E σ B a a' G X om om' R Rf hm h (fun w => comm_theta hm.triple hp hq w _) y.1 y.2 hy.1 hy.2⟩
end GlobalTheory.ThK.Dbl
