-- Prove2me | Theorems.hex_17.hex_23.Thm_SquareMaximality_Windows_card_internalRuns
-- name    : SquareMaximality.Windows.card_internalRuns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:34.331374+00:00
-- url     : https://prove2.me/theorems/172328d2-2ae7-554b-9a77-6718f1a441a6
-- title:
--   Windows: card internal Runs
-- statement:
--   The Windows construction uses the card internal Runs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L149-L151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L149-L151

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.card_internalRuns (L : ℕ) (B : Finset ℕ) :
    (internalRuns L B).card = (internalRunStarts L B).card := by sorry
