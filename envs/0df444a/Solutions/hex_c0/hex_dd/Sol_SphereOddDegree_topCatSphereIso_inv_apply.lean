-- Prove2me | solution 1 for SphereOddDegree.topCatSphereIso_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:35:48.440664+00:00
-- url     : https://prove2.me/submissions/1bd58c14-2ad3-48bc-af46-2b0d3da3ea0f

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (y : Sphere n) :
    (topCatSphereIso n).inv y = (ULift.up y : (TopCat.sphere.{0} n : Type)) := rfl
end SphereOddDegree
