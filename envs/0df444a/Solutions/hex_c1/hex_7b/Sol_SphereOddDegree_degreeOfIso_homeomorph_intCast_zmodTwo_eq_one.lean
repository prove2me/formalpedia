-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_homeomorph_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:12.803462+00:00
-- url     : https://prove2.me/submissions/39d070e6-c725-4b6d-af7c-7cb98f6ff1a9

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_10.hex_12.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_of_eq_one_or_neg_one
import Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (h : Sphere n ≃ₜ Sphere n) :
    ((degreeOfIso e (h : C(Sphere n, Sphere n)) : ZMod 2)) = 1 :=
  intCast_zmodTwo_eq_one_of_eq_one_or_neg_one
    (degreeOfIso_homeomorph_eq_one_or_neg_one e h)
end SphereOddDegree
