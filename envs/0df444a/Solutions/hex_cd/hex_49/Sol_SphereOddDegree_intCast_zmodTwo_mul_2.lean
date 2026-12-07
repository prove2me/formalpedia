-- Prove2me | solution 2 for SphereOddDegree.intCast_zmodTwo_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:36:47.434579+00:00
-- url     : https://prove2.me/submissions/4cdea629-fa7e-43c4-89fa-5c8c58b25a91

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (z w : ℤ) :
    ((z * w : ℤ) : ZMod 2) = (z : ZMod 2) * (w : ZMod 2) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
