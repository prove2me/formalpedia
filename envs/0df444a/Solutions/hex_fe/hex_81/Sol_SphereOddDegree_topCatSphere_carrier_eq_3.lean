-- Prove2me | solution 3 for SphereOddDegree.topCatSphere_carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:58.684379+00:00
-- url     : https://prove2.me/submissions/d96facfa-7318-41ad-b113-247368a2e5c6

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) = ULift.{u, 0} (Sphere n) := by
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
  | (try unfold ULift; try unfold Sphere; first | rfl | omega | ring | norm_num | simp_all | grind)
