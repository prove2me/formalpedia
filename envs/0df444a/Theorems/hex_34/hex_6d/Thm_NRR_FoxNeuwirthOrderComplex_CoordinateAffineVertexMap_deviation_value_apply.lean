-- Prove2me | Theorems.hex_34.hex_6d.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_deviation_value_apply
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.deviation_value_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:54.19275+00:00
-- url     : https://prove2.me/theorems/346db07d-efd6-558a-bf33-c27dfee512f5
-- title:
--   Coordinate Affine Vertex Map: deviation value apply
-- statement:
--   Difference coordinates commute with affine interpolation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L103-L112
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L103-L112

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.deviation_value_apply
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (r : Fin (p - 1)) :
    (F.deviation hp).value s w r =
      F.value s w (ReferenceAffineOrbitCount.coordinateLabel hp r) -
        F.value s w (ReferenceAffineOrbitCount.lastLabel hp) := by sorry
