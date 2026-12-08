-- Prove2me | solution 3 for SphereOddDegree.toTopCatSphereSelfMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:03.682501+00:00
-- url     : https://prove2.me/submissions/80d5458e-e9f7-4173-901b-7c74fe57067b

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    toTopCatSphereSelfMap (g.comp f)
      = toTopCatSphereSelfMap f ≫ toTopCatSphereSelfMap g := by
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
  | (try unfold toTopCatSphereSelfMap; try unfold g.comp; first | rfl | omega | ring | norm_num | simp_all | grind)
