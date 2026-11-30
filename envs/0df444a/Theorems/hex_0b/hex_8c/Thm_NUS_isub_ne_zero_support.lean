-- Prove2me | Theorems.hex_0b.hex_8c.Thm_NUS_isub_ne_zero_support
-- name    : NUS.isub_ne_zero_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:11:43.757712+00:00
-- url     : https://prove2.me/theorems/0b8c6a8e-daa2-492b-946f-5b46bba33d69
-- title:
--   NUS: isub ne zero support
-- statement:
--   The NUS construction uses the isub ne zero support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L108-L115
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L108-L115

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.isub_ne_zero_support {α : Type*} [DecidableEq α] {a b k : α}
    (h : isub a b k ≠ 0) : k = a ∨ k = b := by sorry
