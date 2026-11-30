-- Prove2me | Theorems.hex_2c.hex_b0.Thm_GlobalTheory_padic_tensor_numberField_isReduced
-- name    : GlobalTheory.padic_tensor_numberField_isReduced
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:46:18.236562+00:00
-- url     : https://prove2.me/theorems/2cb0b77f-fad1-4128-b485-e48343f2e1dd
-- title:
--   Global Theory: padic tensor number Field is Reduced
-- statement:
--   The Global Theory construction uses the padic tensor number Field is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicTensorNumberFieldIsReduced.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicTensorNumberFieldIsReduced.lean#L7-L14

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_cf.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorNumberFieldIsReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
open GlobalTheory

theorem GlobalTheory.padic_tensor_numberField_isReduced :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F],
      IsReduced (TensorProduct ℚ ℚ_[p] F) := by sorry
