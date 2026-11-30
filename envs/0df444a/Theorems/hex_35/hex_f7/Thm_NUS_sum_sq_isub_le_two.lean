-- Prove2me | Theorems.hex_35.hex_f7.Thm_NUS_sum_sq_isub_le_two
-- name    : NUS.sum_sq_isub_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:11:46.444789+00:00
-- url     : https://prove2.me/theorems/35f79a37-92bf-4b78-9dce-b9491b87b5ac
-- title:
--   NUS: sum sq isub le two
-- statement:
--   The NUS construction uses the sum sq isub le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L117-L145
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L117-L145

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.sum_sq_isub_le_two {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    ∑ k, (((isub a b k : ℤ) : ℝ) ^ 2) ≤ 2 := by sorry
