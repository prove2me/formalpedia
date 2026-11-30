-- Prove2me | Theorems.hex_05.hex_57.Thm_BN_CP_Pair_vecMulVec_smul_self
-- name    : BN.CP.Pair.vecMulVec_smul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:33.533467+00:00
-- url     : https://prove2.me/theorems/0557589f-6029-59b2-a639-81a2b99bc663
-- title:
--   Pair: vec Mul Vec smul self
-- statement:
--   The Pair construction uses the vec Mul Vec smul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L85-L87
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L85-L87

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.vecMulVec_smul_self (c : ℝ) (x : n → ℝ) :
    vecMulVec (c • x) (c • x) = (c * c) • vecMulVec x x := by sorry

alias «BN».«vecMulVec_smul_self» := BN.CP.Pair.vecMulVec_smul_self
