-- Prove2me | solution 1 for SphereOddDegree.degreeOfIsoTop_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:26:58.379367+00:00
-- url     : https://prove2.me/submissions/c8bc3d87-aa2f-48e1-bf59-b7f8d7170aea

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    degreeOfIsoTop e g = degreeOfIsoTop e h := by
  unfold degreeOfIsoTop
  rw [singularHomologyMap_eq_of_homotopic prism H n]
end SphereOddDegree
