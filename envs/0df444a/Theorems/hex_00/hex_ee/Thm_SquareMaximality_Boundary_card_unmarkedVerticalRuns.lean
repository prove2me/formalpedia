-- Prove2me | Theorems.hex_00.hex_ee.Thm_SquareMaximality_Boundary_card_unmarkedVerticalRuns
-- name    : SquareMaximality.Boundary.card_unmarkedVerticalRuns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:01.149933+00:00
-- url     : https://prove2.me/theorems/00ee6ffa-5a45-504e-b563-54398a05c0c7
-- title:
--   Boundary: card unmarked Vertical Runs
-- statement:
--   The Boundary construction uses the card unmarked Vertical Runs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L234-L237
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L234-L237

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.card_unmarkedVerticalRuns (R S : ℕ) (V : Finset LatticePoint) :
    (unmarkedVerticalRuns R S V).card = verticalInternalRunCount R S V := by sorry
