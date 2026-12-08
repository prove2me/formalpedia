-- Prove2me | solution 3 for SphereOddDegree.topCatSphereIso_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:37:25.929969+00:00
-- url     : https://prove2.me/submissions/7a716a96-d6a3-494a-9524-3fd3275af75b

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
  | (try unfold Sphere; first | rfl | omega | ring | norm_num | simp_all | grind)
