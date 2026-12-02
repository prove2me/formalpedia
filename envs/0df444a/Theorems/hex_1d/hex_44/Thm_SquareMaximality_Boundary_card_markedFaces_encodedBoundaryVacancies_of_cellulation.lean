-- Prove2me | Theorems.hex_1d.hex_44.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies_of_cellulation
-- name    : SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies_of_cellulation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:51.599526+00:00
-- url     : https://prove2.me/theorems/1d444f79-9fa3-5d84-8ca4-a9e4d6bc6762
-- title:
--   Boundary: card marked Faces encoded Boundary Vacancies of cellulation
-- statement:
--   The manuscript's normalized setting.  Connected minimality discharges
--   the row/column side conditions, and boundary attachment supplies the precise
--   vacancy set.  The finite planar cellulation certificate is the sole remaining
--   hypothesis.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L573-L601
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L573-L601

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open Multigraph

theorem SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies_of_cellulation
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (hcell : GridCellulationCertificate R S
      (boundaryVacancies R S (encodedVacancies R S A))) :
    (markedFaces R S (boundaryVacancies R S (encodedVacancies R S A))).card =
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) := by sorry
