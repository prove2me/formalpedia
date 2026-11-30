-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:51.223767+00:00
-- url     : https://prove2.me/submissions/4a04af90-7911-4a70-a6be-0b9ecf9918c8

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_55.hex_dd.Thm_SphereOddDegree_degreeOfIso_const


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    S.degree hn (ContinuousMap.const (Sphere n) c) = 0 :=
  degreeOfIso_const (S.orientation.iso n hn) (by omega) c
end SphereOddDegree.SphereDegreeSetup
