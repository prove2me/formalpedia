-- Prove2me | solution 1 for SphereOddDegree.topCatSphere_carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:37.061386+00:00
-- url     : https://prove2.me/submissions/3db733a9-732b-4224-a9ed-59083916e650

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) = ULift.{u, 0} (Sphere n) :=
  rfl
end SphereOddDegree
