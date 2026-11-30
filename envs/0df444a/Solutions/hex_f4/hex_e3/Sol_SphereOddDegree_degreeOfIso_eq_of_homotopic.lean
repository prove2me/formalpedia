-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:38:39.207235+00:00
-- url     : https://prove2.me/submissions/ee9b5100-2348-4dc5-9224-7578559f224f

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_88.hex_63.Thm_SphereOddDegree_inducedOnTopHomology_eq_of_homotopic

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    (prism : SingularPrismOperator) {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreeOfIso e f = degreeOfIso e g := by
  unfold degreeOfIso
  rw [inducedOnTopHomology_eq_of_homotopic prism h]
end SphereOddDegree
