-- Prove2me | Theorems.hex_0b.hex_d4.Thm_exists_mobiusFun_lt
-- name    : exists_mobiusFun_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:40:26.51123+00:00
-- url     : https://prove2.me/theorems/0bd4f910-3f15-4fef-8ae0-14dec48043cc
-- title:
--   exists mobius Fun lt: exists mobius Fun lt
-- statement:
--   `mobiusFun c` can push any interior point below any positive level, for large `c`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L24-L34
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L24-L34

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem exists_mobiusFun_lt {r ε : NNReal} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ c : NNReal, 0 < c ∧ mobiusFun c r < ε := by sorry
