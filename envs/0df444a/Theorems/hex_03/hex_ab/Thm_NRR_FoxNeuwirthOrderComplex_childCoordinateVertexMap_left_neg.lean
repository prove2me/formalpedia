-- Prove2me | Theorems.hex_03.hex_ab.Thm_NRR_FoxNeuwirthOrderComplex_childCoordinateVertexMap_left_neg
-- name    : NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_left_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:34.092638+00:00
-- url     : https://prove2.me/theorems/03ab45a9-2695-5009-b8ee-a454f9be0c2d
-- title:
--   Fox Neuwirth Order Complex: child Coordinate Vertex Map left neg
-- statement:
--   Vertex values are strictly negative at the lower endpoint.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L322-L329
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L322-L329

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

theorem NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_left_neg
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    ∀ c i, (childCoordinateVertexMap hp hA phi (C, SignedInterval.left)).vertexValue c i < 0 := by sorry
