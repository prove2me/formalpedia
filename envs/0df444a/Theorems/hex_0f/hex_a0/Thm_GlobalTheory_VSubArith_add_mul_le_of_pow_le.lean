-- Prove2me | Theorems.hex_0f.hex_a0.Thm_GlobalTheory_VSubArith_add_mul_le_of_pow_le
-- name    : GlobalTheory.VSubArith.add_mul_le_of_pow_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:40.591219+00:00
-- url     : https://prove2.me/theorems/0fa0db71-0da0-5b97-a708-bc1d4ad7e750
-- title:
--   VSub Arith: add mul le of pow le
-- statement:
--   The VSub Arith construction uses the add mul le of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L24-L32

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VSubArith

theorem GlobalTheory.VSubArith.add_mul_le_of_pow_le : ∀ (p L m : ℕ), 2 ≤ p → ∃ M0 : ℕ, ∀ n v : ℕ, M0 ≤ n → p ^ v ≤ n → (v + m) * L ≤ n := by sorry
