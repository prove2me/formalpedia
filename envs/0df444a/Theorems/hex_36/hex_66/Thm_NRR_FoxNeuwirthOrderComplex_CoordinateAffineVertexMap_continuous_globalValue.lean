-- Prove2me | Theorems.hex_36.hex_66.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_continuous_globalValue
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.continuous_globalValue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:23.105806+00:00
-- url     : https://prove2.me/theorems/36660f82-cc9b-5179-9509-a1b817684417
-- title:
--   Coordinate Affine Vertex Map: continuous global Value
-- statement:
--   The global affine map is continuous on the finite barycentric realization.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L79-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L79-L84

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.continuous_globalValue
    (F : CoordinateAffineVertexMap p) :
    Continuous F.globalValue := by sorry
