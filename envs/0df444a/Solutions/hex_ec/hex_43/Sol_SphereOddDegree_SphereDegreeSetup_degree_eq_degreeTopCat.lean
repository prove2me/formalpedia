-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_eq_degreeTopCat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:46.322188+00:00
-- url     : https://prove2.me/submissions/ff3f5f55-459d-4a25-a7a9-25d78c034615

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    S.degree hn f = S.degreeTopCat hn (toTopCatSphereSelfMap f) := rfl
end SphereOddDegree.SphereDegreeSetup
