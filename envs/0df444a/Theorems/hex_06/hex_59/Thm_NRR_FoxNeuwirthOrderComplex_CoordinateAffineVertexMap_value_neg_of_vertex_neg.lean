-- Prove2me | Theorems.hex_06.hex_59.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_value_neg_of_vertex_neg
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.value_neg_of_vertex_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:23.168514+00:00
-- url     : https://prove2.me/theorems/065983d2-2209-5c4c-9e3f-4c448b54ff8b
-- title:
--   Coordinate Affine Vertex Map: value neg of vertex neg
-- statement:
--   If every coordinate at every vertex is negative, every affine coordinate is negative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L142-L156
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L142-L156

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.value_neg_of_vertex_neg
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (hneg : ∀ c i, F.vertexValue c i < 0)
    (i : Fin p) :
    F.value s w i < 0 := by sorry
