-- Prove2me | Theorems.hex_28.hex_41.Thm_PositivityTheory_ThKEst_lineGen_of
-- name    : PositivityTheory.ThKEst.lineGen_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:13:22.186974+00:00
-- url     : https://prove2.me/theorems/2841681a-059c-5b48-9474-0bdb2cfbf350
-- title:
--   Th KEst: line Gen of
-- statement:
--   The Th KEst construction uses the line Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineGen.lean#L135-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineGen.lean#L135-L166

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open ExponentialLineGeneration

theorem PositivityTheory.ThKEst.lineGen_of : LineGen := by sorry
