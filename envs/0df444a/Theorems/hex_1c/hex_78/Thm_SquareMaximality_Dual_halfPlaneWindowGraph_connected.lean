-- Prove2me | Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_halfPlaneWindowGraph_connected
-- name    : SquareMaximality.Dual.halfPlaneWindowGraph_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:34.307157+00:00
-- url     : https://prove2.me/theorems/1c78e035-7c09-5a87-b941-7aac1f35307e
-- title:
--   Dual: half Plane Window Graph connected
-- statement:
--   Every sufficiently large canonical half-plane window is connected.  Its
--   shape is the full strip above row `z.2`, together with the bottom segment
--   ending at `z`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1237-L1303
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1237-L1303

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.halfPlaneWindowGraph_connected
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) :
    (halfPlaneWindowGraph z X Y).Connected := by sorry
