-- Prove2me | solution 1 for SphereOddDegree.SphereOrientationPos.degree_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:14:44.92084+00:00
-- url     : https://prove2.me/submissions/698f902e-96f9-423d-ba2e-7bb62fbd846a

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)
namespace SphereOddDegree.SphereOrientationPos
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (f g : C(Sphere n, Sphere n)) :
    o.degree hn (g.comp f) = o.degree hn g * o.degree hn f :=
  degreeOfIso_comp (o.iso n hn) f g
end SphereOddDegree.SphereOrientationPos
