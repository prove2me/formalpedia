-- Prove2me | Theorems.hex_23.hex_e9.Thm_P2M_PositivityTheory_ThKEst_ExponentialLineGeneration_piInf_tmul__ad7fab27a009
-- name    : P2M_PositivityTheory_ThKEst_ExponentialLineGeneration_piInf_tmul__ad7fab27a009
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:41.548132+00:00
-- url     : https://prove2.me/theorems/23e970ad-335b-55ba-86a7-9ce99ef08070
-- title:
--   P2 M Positivity Theory Th KEst Exponential Line Generation pi Inf tmul  ad7fab27a009: P2 M Positivity Theory Th KEst Exponential Line Generation pi Inf tmul  ad7fab27a009
-- statement:
--   The P2 M Positivity Theory Th KEst Exponential Line Generation pi Inf tmul  ad7fab27a009 construction uses the P2 M Positivity Theory Th KEst Exponential Line Generation pi Inf tmul  ad7fab27a009 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineGen.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineGen.lean#L98-L102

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
open PositivityTheory.ThKEst.ExponentialLineGeneration
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKEst_ExponentialLineGeneration_piInf_tmul__ad7fab27a009 {w : InfinitePlace F} (τ : EmbOver E w) (a : AF F) (x : E) :
    piInf τ (a ⊗ₜ[F] x) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) * τ.1 x := by sorry

alias «PositivityTheory».«ThKEst».«ExponentialLineGeneration».«piInf_tmul'» := P2M_PositivityTheory_ThKEst_ExponentialLineGeneration_piInf_tmul__ad7fab27a009
