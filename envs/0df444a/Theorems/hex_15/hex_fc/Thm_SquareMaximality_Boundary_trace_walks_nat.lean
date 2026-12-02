-- Prove2me | Theorems.hex_15.hex_fc.Thm_SquareMaximality_Boundary_trace_walks_nat
-- name    : SquareMaximality.Boundary.trace_walks_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:47:05.253049+00:00
-- url     : https://prove2.me/theorems/15fc53fd-e9a4-583d-b3b8-eb5cb5079fcc
-- title:
--   Boundary: trace walks nat
-- statement:
--   Trace form over the natural adjacency matrices.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1032-L1038
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1032-L1038

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.trace_walks_nat (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph (faceIndices R S)).adjMatrix ℕ ^ n) -
      Matrix.trace ((faceGraph (unmarkedFaces R S V)).adjMatrix ℕ ^ n) =
        closedPlacementCount R S V n := by sorry
