-- Prove2me | Theorems.hex_05.hex_be.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:48.579051+00:00
-- url     : https://prove2.me/theorems/05be362a-b761-41d6-85ba-d6d79698d7ac
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Sch Complete Generating prod one sub mul prod geom Series 30fe39ac5687: P2 M Ground Theory Heights  Heights Rest Terms Sch Complete Generating prod one s
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Sch Complete Generating prod one sub mul prod geom Series 30fe39ac5687 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Sch Complete Generating prod one sub mul prod geom Series 30fe39ac5687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSchCompleteGenerating.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSchCompleteGenerating.lean#L28-L32

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_e6.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsSchur
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_JacobiTrudi
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchCompleteGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating

theorem P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687 {N : ℕ} (y : Fin N → ℂ) :
    (∏ i : Fin N, (1 - PowerSeries.C (y i) * PowerSeries.X)) *
      ∏ i : Fin N, Schur.geomSeries (y i) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«SchCompleteGenerating».«prod_one_sub_mul_prod_geomSeries» := P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687
