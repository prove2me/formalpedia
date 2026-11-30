-- Prove2me | solution 1 for SphereOddDegree.toTopCatSphereMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:36:13.672717+00:00
-- url     : https://prove2.me/submissions/3828d8f0-3fd9-4a5c-8c0f-fa9f7653c984

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n m : ℕ} (f : C(Sphere n, Sphere m))
    (x : (TopCat.sphere.{0} n : Type)) :
    (toTopCatSphereMap f) x = ULift.up (f x.down) := rfl
end SphereOddDegree
