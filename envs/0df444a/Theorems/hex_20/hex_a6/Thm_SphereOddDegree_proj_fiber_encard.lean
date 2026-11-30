-- Prove2me | Theorems.hex_20.hex_a6.Thm_SphereOddDegree_proj_fiber_encard
-- name    : SphereOddDegree.proj_fiber_encard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:29.004459+00:00
-- url     : https://prove2.me/theorems/20a63e46-a117-55b5-a901-fd778aa2e7be
-- title:
--   Sphere Odd Degree: proj fiber encard
-- statement:
--   The fiber of `proj n` over `proj n x` has exactly two elements
--   (`Set.encard` version).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L412-L415
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L412-L415

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_encard {n : ℕ} (x : Sphere n) :
    (proj n ⁻¹' {proj n x}).encard = 2 := by sorry
