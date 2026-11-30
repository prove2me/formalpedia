-- Prove2me | Theorems.hex_41.hex_4e.Thm_classify_connected_interval
-- name    : classify_connected_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:31.393916+00:00
-- url     : https://prove2.me/theorems/414e456a-b8a7-4e80-a9df-25523c1f9cee
-- title:
--   classify connected interval: classify connected interval
-- statement:
--   The classify connected interval construction uses the classify connected interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L271-L289
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L271-L289

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem classify_connected_interval (U : Set Real) (hu : IsOpen U) (hc : IsConnected U) :
  (∃ x y, (Set.Ioo x y = U)) ∨
  (∃ (x : Real), (U = Set.Iio x)) ∨
  (∃ (x : Real), (Set.Ioi x = U)) ∨
  (U = univ) := by sorry
