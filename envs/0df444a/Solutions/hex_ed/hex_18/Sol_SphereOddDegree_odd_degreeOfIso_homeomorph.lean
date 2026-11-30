-- Prove2me | solution 1 for SphereOddDegree.odd_degreeOfIso_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:21:16.800398+00:00
-- url     : https://prove2.me/submissions/542b5632-3edc-4c6d-b2fd-b21ea0d784f4

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    Odd (degreeOfIso e (h : C(Sphere n, Sphere n))) := by
  rcases degreeOfIso_homeomorph_eq_one_or_neg_one e h with hh | hh <;> rw [hh] <;> decide
end SphereOddDegree
