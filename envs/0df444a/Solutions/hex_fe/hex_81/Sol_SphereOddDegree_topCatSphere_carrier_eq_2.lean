-- Prove2me | solution 2 for SphereOddDegree.topCatSphere_carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:34.633295+00:00
-- url     : https://prove2.me/submissions/fd53535d-2e3b-4a06-b7b5-df8aa20d7c80

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) = ULift.{u, 0} (Sphere n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
