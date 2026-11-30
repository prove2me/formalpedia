-- Prove2me | Theorems.hex_18.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:34.632077+00:00
-- url     : https://prove2.me/theorems/1892d20c-ad94-5ca7-8ed9-38e0406f15a0
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets nnreal mul of Real le 551834fd715b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets nnre
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets nnreal mul of Real le 551834fd715b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets nnreal mul of Real le 551834fd715b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo.lean#L28-L34

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Measure
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b (c : NNReal) (C η α : ℝ) :
    (c : ENNReal) * ENNReal.ofReal (C * η ^ α) ≤ ENNReal.ofReal (((c : ℝ) + 1) * C * η ^ α) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«nnreal_mul_ofReal_le» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b
