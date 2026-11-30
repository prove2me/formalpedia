-- Prove2me | solution 1 for SphereOddDegree.not_homotopic_of_degreeOfIso_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:54:10.477548+00:00
-- url     : https://prove2.me/submissions/731344e8-1257-444e-a3e2-d887035d1414

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_f4.hex_e3.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n) {f g : C(Sphere n, Sphere n)}
    (h : degreeOfIso e f ≠ degreeOfIso e g) :
    ¬ ContinuousMap.Homotopic f g :=
  fun hh => h (degreeOfIso_eq_of_homotopic prism e hh)
end SphereOddDegree
