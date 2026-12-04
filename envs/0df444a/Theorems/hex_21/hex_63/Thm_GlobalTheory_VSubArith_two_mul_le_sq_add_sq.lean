-- Prove2me | Theorems.hex_21.hex_63.Thm_GlobalTheory_VSubArith_two_mul_le_sq_add_sq
-- name    : GlobalTheory.VSubArith.two_mul_le_sq_add_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:43.450489+00:00
-- url     : https://prove2.me/theorems/21635b30-f50f-5d22-a227-4de568a3671a
-- title:
--   VSub Arith: two mul le sq add sq
-- statement:
--   The VSub Arith construction uses the two mul le sq add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLarge.lean#L20-L22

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

theorem GlobalTheory.VSubArith.two_mul_le_sq_add_sq (v L : ℕ) : 2 * (v * L) ≤ v * v + L * L := by sorry
