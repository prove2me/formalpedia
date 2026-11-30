-- Prove2me | Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
-- name    : SphereOddDegree.mem_proj_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:32:13.892489+00:00
-- url     : https://prove2.me/theorems/466bc64a-e7c6-48e6-abf6-1a74d0e8aa47
-- title:
--   Sphere Odd Degree: mem proj fiber
-- statement:
--   Membership criterion for the fiber of `proj n` over `proj n x`: a point `y`
--   lies in the fiber iff it equals `x` or its antipode `-x`. This is the `simp`-form
--   of `proj_eq_iff` phrased as fiber membership.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L383-L386
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L383-L386

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.mem_proj_fiber {n : ℕ} {x y : Sphere n} :
    y ∈ proj n ⁻¹' {proj n x} ↔ y = x ∨ y = -x := by sorry
