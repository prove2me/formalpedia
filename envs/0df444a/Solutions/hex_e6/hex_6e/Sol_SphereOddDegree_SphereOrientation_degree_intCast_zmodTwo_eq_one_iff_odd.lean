-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_intCast_zmodTwo_eq_one_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:39.631275+00:00
-- url     : https://prove2.me/submissions/fcc3447f-0f0b-4678-84c1-fce0ae194e91

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) :
    ((o.degree f : ZMod 2) = 1) ↔ Odd (o.degree f) :=
  degreeOfIso_intCast_zmodTwo_eq_one_iff_odd (o.iso n) f
end SphereOddDegree.SphereOrientation
