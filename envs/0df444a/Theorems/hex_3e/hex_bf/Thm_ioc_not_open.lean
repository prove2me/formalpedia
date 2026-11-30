-- Prove2me | Theorems.hex_3e.hex_bf.Thm_ioc_not_open
-- name    : ioc_not_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:16.871096+00:00
-- url     : https://prove2.me/theorems/3ebf961f-c4f4-5357-bb2c-b87e58721035
-- title:
--   ioc not open: ioc not open
-- statement:
--   The ioc not open construction uses the ioc not open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L50-L85
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L50-L85

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem ioc_not_open (x y : Real) (hxy : x < y) : ¬ IsOpen (Ioc x y) := by sorry
