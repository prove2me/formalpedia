-- Prove2me | Theorems.hex_19.hex_14.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:54.087146+00:00
-- url     : https://prove2.me/theorems/191440d9-0fda-5c2b-acdd-10312a982640
-- title:
--   Coordinate Affine Vertex Map: positive Local Zero Index eq local Zero Index of vertex pos
-- statement:
--   At a positive endpoint the positive local index is the ordinary deviation local index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L222-L230
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L222-L230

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hpos : ∀ c i, 0 < F.vertexValue c i)
    (s : Simplex p (p - 1)) :
    F.positiveLocalZeroIndex hp s = (F.deviation hp).localZeroIndex s := by sorry
