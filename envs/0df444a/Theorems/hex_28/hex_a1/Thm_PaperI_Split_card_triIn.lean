-- Prove2me | Theorems.hex_28.hex_a1.Thm_PaperI_Split_card_triIn
-- name    : PaperI.Split.card_triIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:06.636555+00:00
-- url     : https://prove2.me/theorems/28a10f5e-c999-50ba-b717-0dcf30ab8560
-- title:
--   Split: card tri In
-- statement:
--   The Split construction uses the card tri In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L520-L532
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L520-L532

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

theorem PaperI.Split.card_triIn (S : Finset (Fin G.p)) :
    (Finset.univ.filter (fun t : CliqueTri G =>
        t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S)).card = S.card.choose 3 := by sorry
