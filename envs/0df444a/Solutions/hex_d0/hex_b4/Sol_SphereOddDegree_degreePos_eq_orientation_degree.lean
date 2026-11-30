-- Prove2me | solution 1 for SphereOddDegree.degreePos_eq_orientation_degree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:10:08.045728+00:00
-- url     : https://prove2.me/submissions/8f281c72-7ab8-40f2-afa9-a8bbc6ee4160

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = o.degree hn f := rfl
end SphereOddDegree
