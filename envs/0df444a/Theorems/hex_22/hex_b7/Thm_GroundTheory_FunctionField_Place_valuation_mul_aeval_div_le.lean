-- Prove2me | Theorems.hex_22.hex_b7.Thm_GroundTheory_FunctionField_Place_valuation_mul_aeval_div_le
-- name    : GroundTheory.FunctionField.Place.valuation_mul_aeval_div_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:09:27.803462+00:00
-- url     : https://prove2.me/theorems/22b7ac9f-f4f4-4f34-ad76-de9c33c4d0f3
-- title:
--   Place: valuation mul aeval div le
-- statement:
--   The Place construction uses the valuation mul aeval div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L78-L82

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.valuation_mul_aeval_div_le (v : Place k K) {x : K} (hx : v.valuation x < 1)
    (r : k[X]) {s : k[X]} (hs : s.coeff 0 ≠ 0) :
    v.valuation (x * (aeval x r / aeval x s)) ≤ v.valuation x := by sorry
