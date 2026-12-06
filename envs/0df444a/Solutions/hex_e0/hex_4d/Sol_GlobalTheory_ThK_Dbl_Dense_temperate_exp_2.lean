-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Dense.temperate_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T19:24:36.450345+00:00
-- url     : https://prove2.me/submissions/d8af2bd2-60ea-4ca5-8cf3-bba4eae69306

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Theorems.hex_41.hex_57.Thm_GlobalTheory_CompanionTheory_OM_SchDiff_temperate_exp
import Theorems.hex_1c.hex_fe.Thm_PositivityTheory_RL_Der_temperate_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Complex
theorem _root_.solution : Function.HasTemperateGrowth (fun t : ℝ => cexp (I * t)) := by
  first
  | exact PositivityTheory.RL.Der.temperate_exp
  | (intros; exact PositivityTheory.RL.Der.temperate_exp)
  | (apply PositivityTheory.RL.Der.temperate_exp <;> first | assumption | infer_instance)
