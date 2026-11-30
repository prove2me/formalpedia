-- Prove2me | Theorems.hex_25.hex_5c.Thm_SoberonConvexBody_Cells_iUnion_cell
-- name    : SoberonConvexBody.Cells.iUnion_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:45.42163+00:00
-- url     : https://prove2.me/theorems/255cac7c-094e-58c4-b4d8-0e234f66a90f
-- title:
--   Cells: i Union cell
-- statement:
--   The sixteen cells cover the ambient space.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L56-L60
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L56-L60

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.iUnion_cell (c : HyperplaneCfg) :
    (⋃ s : Walsh4.Pattern, cell c s) = Set.univ := by sorry
