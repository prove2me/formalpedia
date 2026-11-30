-- Prove2me | Theorems.hex_18.hex_62.Thm_NRR_FoxNeuwirthOrderComplex_childPositiveIndex_left_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.childPositiveIndex_left_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:04.164447+00:00
-- url     : https://prove2.me/theorems/18621218-485d-5f12-ba68-e22f7425a894
-- title:
--   Fox Neuwirth Order Complex: child Positive Index left eq zero
-- statement:
--   The lower positive-index cochain is identically zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L342-L351
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L342-L351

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

theorem NRR.FoxNeuwirthOrderComplex.childPositiveIndex_left_eq_zero
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    AffinePrismObstruction.positiveIndex hp
      (childCoordinateVertexMap hp hA phi (C, SignedInterval.left)) = 0 := by sorry
