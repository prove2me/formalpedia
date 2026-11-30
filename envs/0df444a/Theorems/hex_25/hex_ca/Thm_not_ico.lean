-- Prove2me | Theorems.hex_25.hex_ca.Thm_not_ico
-- name    : not_ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:48.057456+00:00
-- url     : https://prove2.me/theorems/25cae451-0d52-4c5d-a16c-f8dfaaddb00a
-- title:
--   not ico: not ico
-- statement:
--   The not ico construction uses the not ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L164-L176
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L164-L176

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem not_ico (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Ico x y = U) : (U = ∅) := by sorry
