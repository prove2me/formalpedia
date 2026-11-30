-- Prove2me | Theorems.hex_36.hex_92.Thm_NUS_isub_apply
-- name    : NUS.isub_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:13.341135+00:00
-- url     : https://prove2.me/theorems/369262fc-ac2d-427d-90e0-abaa6e9a109d
-- title:
--   NUS: isub apply
-- statement:
--   The NUS construction uses the isub apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L66-L68
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L66-L68

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.isub_apply {α : Type*} [DecidableEq α] (a b k : α) :
    isub a b k = (if k = a then (1 : ℤ) else 0) - if k = b then (1 : ℤ) else 0 := by sorry
