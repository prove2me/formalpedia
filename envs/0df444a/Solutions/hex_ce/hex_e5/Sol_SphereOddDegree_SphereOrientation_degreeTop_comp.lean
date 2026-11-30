-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degreeTop_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:54:55.920204+00:00
-- url     : https://prove2.me/submissions/c41c0eb1-843e-44ac-8682-f1d895e3a72d

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_2d.hex_35.Thm_SphereOddDegree_degreeOfIsoTop_comp


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ}
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    o.degreeTop (g ≫ h) = o.degreeTop h * o.degreeTop g :=
  degreeOfIsoTop_comp (o.iso n) g h
end SphereOddDegree.SphereOrientation
