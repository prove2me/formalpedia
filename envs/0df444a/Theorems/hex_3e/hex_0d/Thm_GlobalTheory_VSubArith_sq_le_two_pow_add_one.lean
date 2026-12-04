-- Prove2me | Theorems.hex_3e.hex_0d.Thm_GlobalTheory_VSubArith_sq_le_two_pow_add_one
-- name    : GlobalTheory.VSubArith.sq_le_two_pow_add_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:38.398955+00:00
-- url     : https://prove2.me/theorems/3e0de091-8f3d-546e-8771-0c6b83b0fa93
-- title:
--   VSub Arith: sq le two pow add one
-- statement:
--   The VSub Arith construction uses the sq le two pow add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L6-L18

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

theorem GlobalTheory.VSubArith.sq_le_two_pow_add_one (v : ℕ) : v * v ≤ 2 ^ v + 1 := by sorry
