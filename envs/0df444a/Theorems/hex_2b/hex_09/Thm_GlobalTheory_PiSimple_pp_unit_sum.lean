-- Prove2me | Theorems.hex_2b.hex_09.Thm_GlobalTheory_PiSimple_pp_unit_sum
-- name    : GlobalTheory.PiSimple.pp_unit_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T18:49:17.382171+00:00
-- url     : https://prove2.me/theorems/2b092dd5-2cf8-4cd9-9ea2-281345d1a73f
-- title:
--   Pi Simple: pp unit sum
-- statement:
--   The Pi Simple construction uses the pp unit sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SimpleOverStableSubmodulePiTensor.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SimpleOverStableSubmodulePiTensor.lean#L206-L211

import Mathlib
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOverStableSubmoduleTensorPureKernelSpanStatement
import Definitions.hex_6a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OperatorStablePiTensorPureKernelSpanStatement
import Definitions.hex_30.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOver
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOverStableSubmodulePiTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiSimple
open GlobalTheory.TensHead

theorem GlobalTheory.PiSimple.pp_unit_sum {α : Type} (hα : PP α) : PP (PUnit ⊕ α) := by sorry
