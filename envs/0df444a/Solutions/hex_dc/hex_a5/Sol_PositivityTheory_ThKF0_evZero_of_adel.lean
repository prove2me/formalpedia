-- Prove2me | solution 1 for PositivityTheory.ThKF0.evZero_of_adel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:45.060088+00:00
-- url     : https://prove2.me/submissions/f5c80d8a-1b9f-4707-aec8-aa1f403b854f

import Definitions.hex_39.hex_97.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ModelChangeOf
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
import Theorems.hex_22.hex_68.Thm_PositivityTheory_ThKF0_evBij_of_adel
import Theorems.hex_c4.hex_cc.Thm_PositivityTheory_ThKF0_evZero_of_bij
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
namespace PositivityTheory.ThKF0
theorem _root_.solution (hA : PositivityTheory.Mix.AdelSt) (hDq : SchwartzDq) (h : AdaptedModelEvaluationAtZero) : EvZero := evZero_of_bij (evBij_of_adel hA) hDq h
end PositivityTheory.ThKF0
