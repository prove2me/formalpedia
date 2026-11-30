-- Prove2me | Theorems.hex_30.hex_14.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b
-- name    : P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:50.710381+00:00
-- url     : https://prove2.me/theorems/30147d97-b3e6-52de-a63a-e34c23f29aba
-- title:
--   P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le prod mul pow 9a6d3207231b: P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le prod mul pow 9a6d320723
-- statement:
--   The P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le prod mul pow 9a6d3207231b construction uses the P2 M Ground Theory Heights  Heights Monomial Norm Lower Bound factorial le prod mul pow 9a6d3207231b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PMonomialNormLowerBound.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PMonomialNormLowerBound.lean#L9-L22

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_06.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PMonomialNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset

theorem P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b (i : ℕ) (a : Fin i → ℕ) :
    (∑ j, a j).factorial ≤ (∏ j, (a j).factorial) * i ^ (∑ j, a j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«MonomialNormLowerBound».«factorial_le_prod_mul_pow» := P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b
