-- Prove2me | Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
-- name    : SquareMaximality.Dual.mem_encodedPrimalVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:49.735464+00:00
-- url     : https://prove2.me/theorems/3de008de-4a66-405e-bc2c-d927e93b436f
-- title:
--   Dual: mem encoded Primal Vacancies
-- statement:
--   The Dual construction uses the mem encoded Primal Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L107-L111
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L107-L111

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.mem_encodedPrimalVacancies
    {R S : ℕ} {A : Finset Point} {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ encodedPrimalVacancies R S A ↔
      finPoint p ∈ Boundary.encodedVacancies R S A := by sorry
