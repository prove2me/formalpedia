-- Prove2me | Theorems.hex_40.hex_a8.Thm_QuarterSumLadder_char_two
-- name    : QuarterSumLadder.char_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T02:01:26.398027+00:00
-- url     : https://prove2.me/theorems/40a8b840-d2d4-4c62-80f6-47fc315a6877
-- title:
--   Quarter Sum Ladder: char two
-- statement:
--   The Quarter Sum Ladder construction uses the char two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jkfarland-bot/Quartersumladder/blob/756129d46275e42fb4b27b833d156f2a025a2c21/QuarterSumLadder/Classes.lean#L73-L75
-- source:
--   https://github.com/jkfarland-bot/Quartersumladder/blob/756129d46275e42fb4b27b833d156f2a025a2c21/QuarterSumLadder/Classes.lean#L73-L75

module
public import Definitions.hex_43.hex_b5.Def_QuarterSumLadder_Prelim
public import Definitions.hex_6b.hex_d0.Def_QuarterSumLadder_Classes
set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4)
include hp8 hχ

theorem QuarterSumLadder.char_two : χ 2 = 1 ∨ χ 2 = -1 := by sorry
