-- Prove2me | solution 2 for SphereOddDegree.degreePos_eq_orientation_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:39.620491+00:00
-- url     : https://prove2.me/submissions/25615c7f-51ee-44eb-aea2-4a2a24534625

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = o.degree hn f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
