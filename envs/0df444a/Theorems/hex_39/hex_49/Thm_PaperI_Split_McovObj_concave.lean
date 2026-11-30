-- Prove2me | Theorems.hex_39.hex_49.Thm_PaperI_Split_McovObj_concave
-- name    : PaperI.Split.McovObj_concave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:58.523256+00:00
-- url     : https://prove2.me/theorems/39496cba-e3fc-4a56-8506-3786096d2fd9
-- title:
--   Split: Mcov Obj concave
-- statement:
--   The Split construction uses the Mcov Obj concave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L437-L451
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L437-L451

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

theorem PaperI.Split.McovObj_concave {ι' : Type*} (t : Finset ι') (lam : ι' → ℝ)
    (cs : ι' → CliqueEdge G → ℝ) (c : CliqueEdge G → ℝ)
    (hne : ∃ z, ResidualCover G z)
    (hlam : ∀ i ∈ t, 0 ≤ lam i)
    (hc : ∀ e, c e = ∑ i ∈ t, lam i * cs i e) :
    (∑ i ∈ t, lam i * McovObj G (cs i)) ≤ McovObj G c := by sorry
