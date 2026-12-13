-- Prove2me | solution 2 for SphereOddDegree.toTopCatSphereMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.290891+00:00
-- url     : https://prove2.me/submissions/886a657f-9199-4b2b-b3a4-8d7499c48fc6

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n m : ℕ} (f : C(Sphere n, Sphere m))
    (x : (TopCat.sphere.{0} n : Type)) :
    (toTopCatSphereMap f) x = ULift.up (f x.down) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toTopCatSphereMap; try unfold ULift.up; try unfold x.down; first | rfl | simp_all | ring | omega | grind | aesop)
