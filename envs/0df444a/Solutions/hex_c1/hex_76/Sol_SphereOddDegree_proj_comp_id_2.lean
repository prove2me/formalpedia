-- Prove2me | solution 2 for SphereOddDegree.proj_comp_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:56.363664+00:00
-- url     : https://prove2.me/submissions/effbac40-e915-4f2e-a314-c7fb0bb47aa7

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution (n : ℕ) :
    (proj n).comp (ContinuousMap.id (Sphere n)) = proj n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
