-- Prove2me | Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
-- name    : P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:13:26.853508+00:00
-- url     : https://prove2.me/theorems/27b72381-44c2-5dc4-bfef-e260f242f25f
-- title:
--   P2 M Positivity Theory Th KEst Sieg r Id zero  7cc54c556a5a: P2 M Positivity Theory Th KEst Sieg r Id zero  7cc54c556a5a
-- statement:
--   The P2 M Positivity Theory Th KEst Sieg r Id zero  7cc54c556a5a construction uses the P2 M Positivity Theory Th KEst Sieg r Id zero  7cc54c556a5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LeHeightOfIsTorusElt.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LeHeightOfIsTorusElt.lean#L43-L45

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a : rId F 0 = 1 := by sorry

alias «PositivityTheory».«ThKEst».«Sieg».«rId_zero'» := P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
