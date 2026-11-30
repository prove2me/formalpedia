-- Prove2me | Theorems.hex_11.hex_90.Thm_BN_CP_Pair_pairLeft_eq
-- name    : BN.CP.Pair.pairLeft_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:00.151974+00:00
-- url     : https://prove2.me/theorems/1190c01e-e225-5983-9ea7-f9e5cddc63cb
-- title:
--   Pair: pair Left eq
-- statement:
--   The Pair construction uses the pair Left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L51-L60
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L51-L60

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.pairLeft_eq (p : n → ℝ) {i j : n} (hij : i ≠ j) :
    pairLeft p i j = p + p j • (e i - e j) := by sorry

alias «BN».«pairLeft_eq» := BN.CP.Pair.pairLeft_eq
