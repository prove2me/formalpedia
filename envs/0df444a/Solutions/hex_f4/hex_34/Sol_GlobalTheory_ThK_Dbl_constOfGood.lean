-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.constOfGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:32.189312+00:00
-- url     : https://prove2.me/submissions/5fa6ea8b-fa55-4646-b842-e8c6547d3edc

import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_07.hex_81.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_ConstOfGood
import Theorems.hex_1a.hex_cf.Thm_GlobalTheory_Published_HeckeLEntireAndNonzeroAtOne_holds
import Theorems.hex_50.hex_17.Thm_GlobalTheory_ThK_Dbl_constOfGood_of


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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.HeckeBridge GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hS : GlobalTheory.Published.StrongApproxSU) : ConstOfGood :=
  constOfGood_of hS GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne_holds
end GlobalTheory.ThK.Dbl
