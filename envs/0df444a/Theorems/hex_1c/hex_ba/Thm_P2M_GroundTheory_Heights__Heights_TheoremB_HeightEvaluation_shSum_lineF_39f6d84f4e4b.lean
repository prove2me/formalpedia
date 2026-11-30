-- Prove2me | Theorems.hex_1c.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_shSum_lineF_39f6d84f4e4b
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_shSum_lineF_39f6d84f4e4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:34.462882+00:00
-- url     : https://prove2.me/theorems/1cbab013-46bf-53cd-be01-e0fe58e7a287
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Height Evaluation sh Sum line F 39f6d84f4e4b: P2 M Ground Theory Heights  Heights Theorem B Height Evaluation sh Sum line F 39f6d84f4e4b
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Height Evaluation sh Sum line F 39f6d84f4e4b construction uses the P2 M Ground Theory Heights  Heights Theorem B Height Evaluation sh Sum line F 39f6d84f4e4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L13-L19

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Definitions.hex_ff.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TotSumLineF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_shSum_lineF_39f6d84f4e4b (d : IndexData) (u : Idx d → ℚ) :
    (shSum d (lineF d u) : ℝ) = -((d.D : ℝ) + 1) * (degAt d u : ℝ) *
      ∑ τ : Fin d.f, ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), (u (τ, i) : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«HeightEvaluation».«shSum_lineF» := P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_shSum_lineF_39f6d84f4e4b
