-- Prove2me | Theorems.hex_0b.hex_29.Thm_PaperI_Split_weight_le_one
-- name    : PaperI.Split.weight_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:22.791066+00:00
-- url     : https://prove2.me/theorems/0b294e2a-dd50-456e-8e76-1abb262846ad
-- title:
--   Split: weight le one
-- statement:
--   In a feasible packing every triangle weight is ≤ 1: it is one nonneg term of some edge's
--       load, which is ≤ 1.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L94-L101
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L94-L101

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.weight_le_one {w : Triangle G → ℝ} (hw : FeasiblePacking G w) (T : Triangle G) :
    w T ≤ 1 := by sorry
