-- Prove2me | Theorems.hex_3c.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_scalarValue_smul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.scalarValue_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:54.760534+00:00
-- url     : https://prove2.me/theorems/3c0e3cd2-1289-54f7-bbad-797c6b87f5c3
-- title:
--   Equivariant Prism Vertex Parameters: scalar Value smul
-- statement:
--   Scalar values are invariant under the diagonal action.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L246-L254
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L246-L254

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.scalarValue_smul
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (g : PrimeSymmetry hp)
    (x : GlobalVertex hp N L) (j : Fin p) :
    scalarValue hp N L a (g • x) (g • j) = scalarValue hp N L a x j := by sorry
