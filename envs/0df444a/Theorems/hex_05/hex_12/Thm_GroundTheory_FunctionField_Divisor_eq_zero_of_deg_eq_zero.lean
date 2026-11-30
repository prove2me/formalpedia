-- Prove2me | Theorems.hex_05.hex_12.Thm_GroundTheory_FunctionField_Divisor_eq_zero_of_deg_eq_zero
-- name    : GroundTheory.FunctionField.Divisor.eq_zero_of_deg_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:44.581994+00:00
-- url     : https://prove2.me/theorems/0512f224-1552-5eff-9dd5-18b30f8db33f
-- title:
--   Divisor: eq zero of deg eq zero
-- statement:
--   The Divisor construction uses the eq zero of deg eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L40-L52

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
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
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
open GroundTheory.FunctionField.Divisor
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Divisor.eq_zero_of_deg_eq_zero {D : Divisor k K} (hD : 0 ≤ D) (h : deg D = 0) : D = 0 := by sorry
