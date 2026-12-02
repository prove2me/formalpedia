-- Prove2me | Theorems.hex_0d.hex_5a.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies
-- name    : SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:44.527938+00:00
-- url     : https://prove2.me/theorems/0d5a92ec-9111-5d38-b033-5db74a3afc8d
-- title:
--   Boundary: card marked Faces encoded Boundary Vacancies
-- statement:
--   Marked-face count in the normalized connected setting.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Euler.lean#L523-L535
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Euler.lean#L523-L535

import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
open Windows
noncomputable section

theorem SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected) :
    (markedFaces R S
      (boundaryVacancies R S (encodedVacancies R S A))).card =
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) := by sorry
