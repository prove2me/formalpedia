-- Prove2me | Theorems.hex_0c.hex_6c.Thm_SquareMaximality_Boundary_card_boundaryVacancies_add_card_interiorVacancies
-- name    : SquareMaximality.Boundary.card_boundaryVacancies_add_card_interiorVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:40.35331+00:00
-- url     : https://prove2.me/theorems/0c6c8a99-8244-5c41-950e-582097b1f340
-- title:
--   Boundary: card boundary Vacancies add card interior Vacancies
-- statement:
--   The Boundary construction uses the card boundary Vacancies add card interior Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L107-L116
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L107-L116

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.card_boundaryVacancies_add_card_interiorVacancies
    (R S : ℕ) (V : Finset LatticePoint) :
    (boundaryVacancies R S V).card + (interiorVacancies R S V).card = V.card := by sorry
