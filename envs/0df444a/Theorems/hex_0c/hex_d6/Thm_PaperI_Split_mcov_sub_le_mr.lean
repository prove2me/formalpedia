-- Prove2me | Theorems.hex_0c.hex_d6.Thm_PaperI_Split_mcov_sub_le_mr
-- name    : PaperI.Split.mcov_sub_le_mr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:41.065298+00:00
-- url     : https://prove2.me/theorems/0cd61fe2-1867-45e1-a788-633e20fecbb0
-- title:
--   Split: mcov sub le mr
-- statement:
--   The Split construction uses the mcov sub le mr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1090-L1121
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1090-L1121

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

theorem PaperI.Split.mcov_sub_le_mr :
    G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) ≤ G.Mr := by sorry
