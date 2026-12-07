-- Prove2me | solution 2 for PositivityTheory.ThKR.Mp.continuous_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:24.179102+00:00
-- url     : https://prove2.me/submissions/64be101e-3897-440d-bea9-c0036dc1ce25

import Definitions.hex_04.hex_82.Def_Development_WeilBound_ThetaLifts_Reductions_LocalLift
import Definitions.hex_39.hex_8f.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology PositivityTheory.ThKR.LL
open scoped Real ContDiff
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Mp
variable (l : Type) [Fintype l] [DecidableEq l]
variable {l}
theorem solution : Continuous fun g : G l => ((pr g, fun f => om g f) : Sp l × (L2 l → L2 l)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
