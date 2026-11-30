-- Prove2me | Theorems.hex_1c.hex_d9.Thm_icc_not_open
-- name    : icc_not_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:00.286841+00:00
-- url     : https://prove2.me/theorems/1cd9b038-7f5d-4209-a3bb-9d4aee61b83b
-- title:
--   icc not open: icc not open
-- statement:
--   The icc not open construction uses the icc not open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L134-L148
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L134-L148

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem icc_not_open (x y : Real) (hxy : x < y) : ¬ IsOpen (Icc x y) := by sorry
