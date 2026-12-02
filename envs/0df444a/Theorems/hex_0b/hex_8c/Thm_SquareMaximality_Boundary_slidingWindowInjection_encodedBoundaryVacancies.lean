-- Prove2me | Theorems.hex_0b.hex_8c.Thm_SquareMaximality_Boundary_slidingWindowInjection_encodedBoundaryVacancies
-- name    : SquareMaximality.Boundary.slidingWindowInjection_encodedBoundaryVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:08.006751+00:00
-- url     : https://prove2.me/theorems/0b8cf462-9ce2-54d6-aeea-a612f7382dfc
-- title:
--   Boundary: sliding Window Injection encoded Boundary Vacancies
-- statement:
--   Therefore the manuscript's finite sliding injection is available for the
--   boundary-attached encoded vacancy set.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L364-L369
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L364-L369

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.slidingWindowInjection_encodedBoundaryVacancies
    (R S p : ℕ) (A : Finset Point) :
    SlidingWindowInjection R S p
      (boundaryVacancies R S (encodedVacancies R S A)) := by sorry
