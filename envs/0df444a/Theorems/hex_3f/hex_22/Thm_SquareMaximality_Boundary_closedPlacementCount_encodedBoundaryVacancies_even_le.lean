-- Prove2me | Theorems.hex_3f.hex_22.Thm_SquareMaximality_Boundary_closedPlacementCount_encodedBoundaryVacancies_even_le
-- name    : SquareMaximality.Boundary.closedPlacementCount_encodedBoundaryVacancies_even_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:34.739428+00:00
-- url     : https://prove2.me/theorems/3f223e20-8a49-5767-987b-ede9992b2c9e
-- title:
--   Boundary: closed Placement Count encoded Boundary Vacancies even le
-- statement:
--   After inserting the exact even closed-word coefficients, both span
--   directions contribute the same central binomial coefficient.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L90-L104
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L90-L104

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedPlacementCount_encodedBoundaryVacancies_even_le
    (R S : ℕ) (A : Finset Point) (a : ℕ) :
    closedPlacementCount R S
      (boundaryVacancies R S (encodedVacancies R S A)) (2 * a) ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card *
          (Nat.choose (2 * a) a) ^ 2 +
        (horizontalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) +
          verticalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A))) *
          Nat.choose (2 * (2 * a)) (2 * a) := by sorry
