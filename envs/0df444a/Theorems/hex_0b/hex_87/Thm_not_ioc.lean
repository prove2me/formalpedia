-- Prove2me | Theorems.hex_0b.hex_87.Thm_not_ioc
-- name    : not_ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:54.436239+00:00
-- url     : https://prove2.me/theorems/0b872069-c9f5-5228-815e-89f932ac2d76
-- title:
--   not ioc: not ioc
-- statement:
--   The not ioc construction uses the not ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L150-L162
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L150-L162

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem not_ioc (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Ioc x y = U) : (U = ∅) := by sorry
