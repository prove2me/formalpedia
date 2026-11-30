-- Prove2me | Theorems.hex_17.hex_77.Thm_PaperI_Split_w1_value
-- name    : PaperI.Split.w1_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:49.262956+00:00
-- url     : https://prove2.me/theorems/17778f68-b40a-4141-862e-955dfac4616f
-- title:
--   Split: w1 value
-- statement:
--   The Split construction uses the w1 value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L316-L325
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L316-L325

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

theorem PaperI.Split.w1_value :
    (∑ T, w1 G T) = ∑ e : CliqueEdge G, min (kappa G e) 1 := by sorry
