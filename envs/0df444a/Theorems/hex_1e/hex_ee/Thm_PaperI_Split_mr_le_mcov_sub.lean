-- Prove2me | Theorems.hex_1e.hex_ee.Thm_PaperI_Split_mr_le_mcov_sub
-- name    : PaperI.Split.mr_le_mcov_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:13.608557+00:00
-- url     : https://prove2.me/theorems/1eeef932-432c-5a3a-9bfd-3c53815d4857
-- title:
--   Split: mr le mcov sub
-- statement:
--   The Split construction uses the mr le mcov sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1068-L1083
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1068-L1083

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

theorem PaperI.Split.mr_le_mcov_sub :
    G.Mr ≤ G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) := by sorry
