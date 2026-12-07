-- Prove2me | solution 2 for SphereOddDegree.toTopCatSphereSelfMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:04.522486+00:00
-- url     : https://prove2.me/submissions/4635d83f-170f-4798-b45f-646c04fd7515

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
