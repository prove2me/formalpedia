-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_antipodal_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:11:01.651139+00:00
-- url     : https://prove2.me/submissions/5dd6e22b-855f-4b93-86f1-e1cc7d8ebb97

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_84.hex_70.Thm_SphereOddDegree_degreeOfIso_antipodal_intCast_zmodTwo_eq_one


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    ((S.degree hn (antipodal n) : ZMod 2)) = 1 :=
  degreeOfIso_antipodal_intCast_zmodTwo_eq_one (S.orientation.iso n hn)
end SphereOddDegree.SphereDegreeSetup
