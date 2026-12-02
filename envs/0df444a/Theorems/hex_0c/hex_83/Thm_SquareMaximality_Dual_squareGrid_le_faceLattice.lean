-- Prove2me | Theorems.hex_0c.hex_83.Thm_SquareMaximality_Dual_squareGrid_le_faceLattice
-- name    : SquareMaximality.Dual.squareGrid_le_faceLattice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:14.860279+00:00
-- url     : https://prove2.me/theorems/0c837fcb-246c-52e5-8d1e-37c7eec775b8
-- title:
--   Dual: square Grid le face Lattice
-- statement:
--   The finite square grid is a subgraph of the natural square lattice.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L59-L76
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L59-L76

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGrid_le_faceLattice (n : ℕ) :
    squareGrid n ≤ Boundary.faceLattice.comap (squareGridCoord n) := by sorry
