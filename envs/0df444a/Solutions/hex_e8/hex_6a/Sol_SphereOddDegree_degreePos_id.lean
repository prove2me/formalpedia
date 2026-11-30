-- Prove2me | solution 1 for SphereOddDegree.degreePos_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:40.063913+00:00
-- url     : https://prove2.me/submissions/255fe0c2-77a4-40d6-b9f7-0b6022d0bd12

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeOfIso_id



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n) :
    degreePos o hn (ContinuousMap.id (Sphere n)) = 1 :=
  degreeOfIso_id (o.iso n hn)
end SphereOddDegree
