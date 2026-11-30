-- Prove2me | Theorems.hex_29.hex_e4.Thm_BN_CP_Pair_interpolate_pair
-- name    : BN.CP.Pair.interpolate_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:41.729332+00:00
-- url     : https://prove2.me/theorems/29e4ca2d-4995-57fe-ba13-6da008028d0f
-- title:
--   Pair: interpolate pair
-- statement:
--   The Pair construction uses the interpolate pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L173-L187
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L173-L187

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.interpolate_pair {p : n → ℝ} {i j : n} {h t : ℝ}
    (ht : t * (p i * p j) = h) :
    (1 - t) • vecMulVec p p +
        t • (vecMulVec p p + (p i * p j) • vecMulVec (e i - e j) (e i - e j)) =
      vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j) := by sorry

alias «BN».«interpolate_pair» := BN.CP.Pair.interpolate_pair
