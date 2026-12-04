-- Prove2me | Theorems.hex_15.hex_45.Thm_PositivityTheory_ThKG_Tow_pairEx
-- name    : PositivityTheory.ThKG.Tow.pairEx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:51:44.082907+00:00
-- url     : https://prove2.me/theorems/1545dd6e-c7fb-50eb-a36b-718cc23c43df
-- title:
--   Tow: pair Ex
-- statement:
--   The Tow construction uses the pair Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TowerCodimensionTwo.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TowerCodimensionTwo.lean#L18-L18

import Definitions.hex_3e.hex_d6.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwoOf
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Definitions.hex_9e.hex_f9.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneSkew
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Definitions.hex_c8.hex_15.Def_Development_WeilBound_ThetaLifts_TowerModels_ModelEx
import Definitions.hex_af.hex_a1.Def_Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
import Definitions.hex_ad.hex_d0.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem PositivityTheory.ThKG.Tow.pairEx (h : WeilPairExists) : PairEx := by sorry
