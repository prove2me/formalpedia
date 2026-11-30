-- Prove2me | Theorems.hex_23.hex_1c.Thm_PaperI_Split_sum_w_total
-- name    : PaperI.Split.sum_w_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:35.967043+00:00
-- url     : https://prove2.me/theorems/231c9565-c21b-4caa-8b9a-b157802930e4
-- title:
--   Split: sum w total
-- statement:
--   The Split construction uses the sum w total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L661-L665
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L661-L665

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

theorem PaperI.Split.sum_w_total (S : Finset (Fin G.p)) (W : ℝ) :
    (∑ e : CliqueEdge G, (if (e.val.1 ∈ S ∧ e.val.2 ∈ S) then W else (0:ℝ)))
      = W * (S.card.choose 2 : ℝ) := by sorry
