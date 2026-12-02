-- Prove2me | Theorems.hex_06.hex_99.Thm_SquareMaximality_Boundary_walk_charging_encodedBoundaryVacancies
-- name    : SquareMaximality.Boundary.walk_charging_encodedBoundaryVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:34.517026+00:00
-- url     : https://prove2.me/theorems/0699ce52-507c-5a44-bf00-613efde3d98a
-- title:
--   Boundary: walk charging encoded Boundary Vacancies
-- statement:
--   The walk charging bound is unconditional for the canonical encoded
--   boundary-vacancy set, because its sliding injection has been constructed.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L152-L165
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L152-L165

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk

theorem SquareMaximality.Boundary.walk_charging_encodedBoundaryVacancies
    {n : ℕ} (R S : ℕ) (A : Finset Point) (ω : Word n) :
    (walkMeetingStarts R S
      (boundaryVacancies R S (encodedVacancies R S A)) ω).card ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        (spanX ω + 1) * horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        (spanY ω + 1) * verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) := by sorry
