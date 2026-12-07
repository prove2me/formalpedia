-- Prove2me | solution 2 for SphereOddDegree.SphereOrientation.degreeTop_toTopCatSphereSelfMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:27.97528+00:00
-- url     : https://prove2.me/submissions/c8384281-dc0f-436b-a852-36fcf3f8e930

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
theorem solution {n : ℕ} (f : C(Sphere n, Sphere n)) :
    o.degree f = o.degreeTop (toTopCatSphereSelfMap f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
