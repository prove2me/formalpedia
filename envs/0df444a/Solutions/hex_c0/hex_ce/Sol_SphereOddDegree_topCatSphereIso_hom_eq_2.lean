-- Prove2me | solution 2 for SphereOddDegree.topCatSphereIso_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:38:31.795487+00:00
-- url     : https://prove2.me/submissions/38bf93fb-77b6-410a-891c-619d183400ff

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} :
    (topCatSphereIso n).hom
      = TopCat.ofHom (X := TopCat.sphere.{0} n) (Y := TopCat.of (Sphere n))
          (topCatSphereHomeomorph n : C((TopCat.sphere.{0} n : Type), Sphere n)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
