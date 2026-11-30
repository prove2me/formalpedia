-- Prove2me | Theorems.hex_43.hex_9d.Thm_SphereOddDegree_proj_fiber_ncard_eq_two
-- name    : SphereOddDegree.proj_fiber_ncard_eq_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:18.694992+00:00
-- url     : https://prove2.me/theorems/439d610e-0dc4-563d-b896-2d93497a0d65
-- title:
--   Sphere Odd Degree: proj fiber ncard eq two
-- statement:
--   Every fiber of `proj n` has exactly two elements (`Set.ncard` version).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L448-L451
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L448-L451

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_ncard_eq_two {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).ncard = 2 := by sorry
