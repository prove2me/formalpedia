-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degreeTop_toTopCatSphereSelfMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:55:44.984407+00:00
-- url     : https://prove2.me/submissions/8f44e722-bf66-4990-874d-7bc1c377d5f9

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) :
    o.degree f = o.degreeTop (toTopCatSphereSelfMap f) := rfl
end SphereOddDegree.SphereOrientation
