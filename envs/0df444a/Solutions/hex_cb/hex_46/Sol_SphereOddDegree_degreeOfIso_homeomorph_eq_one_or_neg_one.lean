-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_homeomorph_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:14:40.218566+00:00
-- url     : https://prove2.me/submissions/03fe2e9b-9db3-4302-99f8-10fc1c0347c7

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_b3.hex_50.Thm_SphereOddDegree_isUnit_degreeOfIso_homeomorph

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    degreeOfIso e (h : C(Sphere n, Sphere n)) = 1
      ∨ degreeOfIso e (h : C(Sphere n, Sphere n)) = -1 :=
  Int.isUnit_iff.mp (isUnit_degreeOfIso_homeomorph e h)
end SphereOddDegree
