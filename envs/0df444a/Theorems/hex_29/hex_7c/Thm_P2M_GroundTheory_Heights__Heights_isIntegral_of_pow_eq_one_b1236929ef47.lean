-- Prove2me | Theorems.hex_29.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_isIntegral_of_pow_eq_one_b1236929ef47
-- name    : P2M_GroundTheory_Heights__Heights_isIntegral_of_pow_eq_one_b1236929ef47
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:52:41.253913+00:00
-- url     : https://prove2.me/theorems/297cdc68-e1bf-41c6-b350-00b8513d7243
-- title:
--   P2 M Ground Theory Heights  Heights is Integral of pow eq one b1236929ef47: P2 M Ground Theory Heights  Heights is Integral of pow eq one b1236929ef47
-- statement:
--   The P2 M Ground Theory Heights  Heights is Integral of pow eq one b1236929ef47 construction uses the P2 M Ground Theory Heights  Heights is Integral of pow eq one b1236929ef47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L95-L98

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_isIntegral_of_pow_eq_one_b1236929ef47 {x : AlgebraicClosure ℚ} {N : ℕ} (hN : 0 < N) (hx : x ^ N = 1) :
    IsIntegral ℤ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isIntegral_of_pow_eq_one» := P2M_GroundTheory_Heights__Heights_isIntegral_of_pow_eq_one_b1236929ef47
