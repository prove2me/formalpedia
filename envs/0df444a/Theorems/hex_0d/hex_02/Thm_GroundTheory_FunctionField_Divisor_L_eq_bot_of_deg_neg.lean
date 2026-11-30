-- Prove2me | Theorems.hex_0d.hex_02.Thm_GroundTheory_FunctionField_Divisor_L_eq_bot_of_deg_neg
-- name    : GroundTheory.FunctionField.Divisor.L_eq_bot_of_deg_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:21.761958+00:00
-- url     : https://prove2.me/theorems/0d02ef0a-ec6f-50d5-9a66-7ac4edef3f00
-- title:
--   Divisor: L eq bot of deg neg
-- statement:
--   The Divisor construction uses the L eq bot of deg neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L169-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L169-L176

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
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
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.L_eq_bot_of_deg_neg {D : Divisor k K} (hD : deg D < 0) : L D = ⊥ := by sorry
