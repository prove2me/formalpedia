-- Prove2me | Theorems.hex_35.hex_30.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_N_mul_ubar_c1bd1cb6defd
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_N_mul_ubar_c1bd1cb6defd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:54:47.335297+00:00
-- url     : https://prove2.me/theorems/3530b5e5-95e7-40fb-950c-be8e7e0cd8a7
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Height Evaluation N mul ubar c1bd1cb6defd: P2 M Ground Theory Heights  Heights Theorem B Height Evaluation N mul ubar c1bd1cb6defd
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Height Evaluation N mul ubar c1bd1cb6defd construction uses the P2 M Ground Theory Heights  Heights Theorem B Height Evaluation N mul ubar c1bd1cb6defd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TotSumLineF.lean#L29-L35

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_N_mul_ubar_c1bd1cb6defd (d : IndexData) (u : Idx d → ℚ) (τ : Fin d.f) :
    (d.N : ℝ) * ubar d (uR d u) τ = ∑ i : Fin d.N, (u (τ, i) : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«HeightEvaluation».«N_mul_ubar» := P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_N_mul_ubar_c1bd1cb6defd
