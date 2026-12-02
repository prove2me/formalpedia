-- Prove2me | Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
-- name    : SquareMaximality.Boundary.mem_encodedVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:08.931246+00:00
-- url     : https://prove2.me/theorems/2d764fc9-e8f8-5172-b96f-5887b39079bd
-- title:
--   Boundary: mem encoded Vacancies
-- statement:
--   The Boundary construction uses the mem encoded Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L39-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L39-L42

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.mem_encodedVacancies {R S : ℕ} {A : Finset Point} {z : LatticePoint} :
    z ∈ encodedVacancies R S A ↔ z.1 ≤ R ∧ z.2 ≤ S ∧ ofNatPoint z ∉ A := by sorry
