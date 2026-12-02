-- Prove2me | Theorems.hex_44.hex_28.Thm_SquareMaximality_Boundary_boundaryVacancies_disjoint_interiorVacancies
-- name    : SquareMaximality.Boundary.boundaryVacancies_disjoint_interiorVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:17.044731+00:00
-- url     : https://prove2.me/theorems/4428d83b-6fbe-43ce-9a5a-73a1f10147f8
-- title:
--   Boundary: boundary Vacancies disjoint interior Vacancies
-- statement:
--   The Boundary construction uses the boundary Vacancies disjoint interior Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L95-L98
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L95-L98

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.boundaryVacancies_disjoint_interiorVacancies
    (R S : ℕ) (V : Finset LatticePoint) :
    Disjoint (boundaryVacancies R S V) (interiorVacancies R S V) := by sorry
