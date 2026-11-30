-- Prove2me | Theorems.hex_2f.hex_9c.Thm_E607_collinearSym2
-- name    : E607.collinearSym2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:47.574539+00:00
-- url     : https://prove2.me/theorems/2f9c528c-6a49-57a7-94fc-ad4770092b85
-- title:
--   E607: collinear Sym2
-- statement:
--   collinear p q r ↔ collinear q p r (swapping first two arguments).
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L61-L63
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L61-L63

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607

theorem E607.collinearSym2 (p q r : ℝ × ℝ) : collinear p q r ↔ collinear q p r := by sorry
