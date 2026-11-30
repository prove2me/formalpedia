-- Prove2me | Theorems.hex_38.hex_f7.Thm_GroundTheory_FunctionField_Place_valuation_aeval_eq_one
-- name    : GroundTheory.FunctionField.Place.valuation_aeval_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:09:09.906955+00:00
-- url     : https://prove2.me/theorems/38f72811-68b1-5af4-aef2-cc7f670503bf
-- title:
--   Place: valuation aeval eq one
-- statement:
--   The Place construction uses the valuation aeval eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L68-L76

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

theorem GroundTheory.FunctionField.Place.valuation_aeval_eq_one (v : Place k K) {x : K} (hx : v.valuation x < 1) {s : k[X]}
    (hs : s.coeff 0 ≠ 0) : v.valuation (aeval x s) = 1 := by sorry
