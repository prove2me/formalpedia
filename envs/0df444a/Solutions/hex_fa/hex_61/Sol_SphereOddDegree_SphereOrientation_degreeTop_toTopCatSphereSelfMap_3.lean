-- Prove2me | solution 3 for SphereOddDegree.SphereOrientation.degreeTop_toTopCatSphereSelfMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:13.812769+00:00
-- url     : https://prove2.me/submissions/4bba09bd-9dc9-4cc0-80fa-18ad1f15281d

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
theorem solution {n : ℕ} (f : C(Sphere n, Sphere n)) :
    o.degree f = o.degreeTop (toTopCatSphereSelfMap f) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold o.degree; try unfold o.degreeTop; try unfold toTopCatSphereSelfMap; first | rfl | omega | ring | norm_num | simp_all | grind)
