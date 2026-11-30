-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_right_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:32.755266+00:00
-- url     : https://prove2.me/submissions/ac3cfc33-823a-4b90-a7f6-e19987b2fa26

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_4d.hex_cf.Thm_NRR_NiceMV_eval_right_pos


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    ∀ c i, 0 < (childCoordinateVertexMap hp hA phi (C, SignedInterval.right)).vertexValue c i := by
  intro c i
  exact phi.eval_right_pos _
end NRR.FoxNeuwirthOrderComplex
