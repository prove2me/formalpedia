-- Prove2me | Theorems.hex_27.hex_15.Thm_SphereOddDegree_proj_neg
-- name    : SphereOddDegree.proj_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:25.867746+00:00
-- url     : https://prove2.me/theorems/2715d7d5-2f44-4269-9182-aa1198764360
-- title:
--   Sphere Odd Degree: proj neg
-- statement:
--   The projection identifies antipodal points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L89-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L89-L91

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_neg {n : ℕ} (x : Sphere n) :
    proj n (-x) = proj n x := by sorry
