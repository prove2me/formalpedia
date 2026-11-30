-- Prove2me | Theorems.hex_3b.hex_7c.Thm_relu_iio
-- name    : relu_iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:26:31.663549+00:00
-- url     : https://prove2.me/theorems/3b7c0c4a-577a-4d52-b6ad-91490c18023f
-- title:
--   relu iio: relu iio
-- statement:
--   The relu iio construction uses the relu iio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L597-L637
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L597-L637

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem relu_iio (b : Real) :
  ((relu '' (Set.Iio b) = Set.Ico 0 (relu b)) ∨
  (relu '' (Set.Iio b) = { 0 })) := by sorry
