-- Prove2me | Theorems.hex_41.hex_39.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_summable_log_div_sq_32ae0d32e23a
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_summable_log_div_sq_32ae0d32e23a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:26.897108+00:00
-- url     : https://prove2.me/theorems/4139d54d-a3a0-5f1d-9248-ee8217396ab6
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B summable log div sq 32ae0d32e23a: P2 M Ground Theory Heights  Heights Theorem B summable log div sq 32ae0d32e23a
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B summable log div sq 32ae0d32e23a construction uses the P2 M Ground Theory Heights  Heights Theorem B summable log div sq 32ae0d32e23a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestSummable.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestSummable.lean#L11-L24

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_ce.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestSummable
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
open Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_summable_log_div_sq_32ae0d32e23a : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«summable_log_div_sq» := P2M_GroundTheory_Heights__Heights_TheoremB_summable_log_div_sq_32ae0d32e23a
