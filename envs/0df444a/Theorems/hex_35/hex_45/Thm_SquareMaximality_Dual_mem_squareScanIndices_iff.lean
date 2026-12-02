-- Prove2me | Theorems.hex_35.hex_45.Thm_SquareMaximality_Dual_mem_squareScanIndices_iff
-- name    : SquareMaximality.Dual.mem_squareScanIndices_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:28:07.198166+00:00
-- url     : https://prove2.me/theorems/354528d3-1138-55c5-b591-86215c804fa7
-- title:
--   Dual: mem square Scan Indices iff
-- statement:
--   Membership in the scan-index set is witnessed by a translated current.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L246-L253
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L246-L253

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.mem_squareScanIndices_iff
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (k : ℕ) :
    k ∈ squareScanIndices z hx hy hX hY ↔
      ∃ d : SquareScanShift n X Y, squareScanIndex z hx hy hX hY d = k := by sorry
