-- Prove2me | Theorems.hex_12.hex_17.Thm_PaperI_Split_row_SS
-- name    : PaperI.Split.row_SS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:28.727912+00:00
-- url     : https://prove2.me/theorems/12179ee0-a790-4386-b817-d191533a795f
-- title:
--   Split: row SS
-- statement:
--   The Split construction uses the row SS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L577-L613
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L577-L613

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
set_option maxHeartbeats 1600000

theorem PaperI.Split.row_SS (S : Finset (Fin G.p)) (α γ : ℝ) (e : CliqueEdge G)
    (he : e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)),
        (if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ))
      = α * ((S.card : ℝ) - 2) + γ * ((G.p : ℝ) - S.card) := by sorry
