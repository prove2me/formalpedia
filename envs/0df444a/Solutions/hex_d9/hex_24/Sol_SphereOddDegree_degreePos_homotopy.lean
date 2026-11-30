-- Prove2me | solution 1 for SphereOddDegree.degreePos_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:42.549191+00:00
-- url     : https://prove2.me/submissions/78e23ad7-7109-41f7-b364-6587f83b9f7a

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_a0.hex_2e.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic_unconditional


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreePos o hn f = degreePos o hn g :=
  degreeOfIso_eq_of_homotopic_unconditional (o.iso n hn) h
end SphereOddDegree
