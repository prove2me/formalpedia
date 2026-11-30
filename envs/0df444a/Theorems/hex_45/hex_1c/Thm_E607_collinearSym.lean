-- Prove2me | Theorems.hex_45.hex_1c.Thm_E607_collinearSym
-- name    : E607.collinearSym
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:31:27.278506+00:00
-- url     : https://prove2.me/theorems/451c42a9-7e82-4385-b475-02af522156b0
-- title:
--   E607: collinear Sym
-- statement:
--   collinear p q r ↔ collinear r q p (swapping outer arguments).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L56-L58
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L56-L58

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607

theorem E607.collinearSym (p q r : ℝ × ℝ) : collinear p q r ↔ collinear r q p := by sorry
