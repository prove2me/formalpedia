-- Prove2me | Theorems.hex_40.hex_63.Thm_SphereOddDegree_proj_map_nhds_eq
-- name    : SphereOddDegree.proj_map_nhds_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:52:04.370539+00:00
-- url     : https://prove2.me/theorems/40637102-6693-5126-a298-55096035fe10
-- title:
--   Sphere Odd Degree: proj map nhds eq
-- statement:
--   `proj n` maps the neighborhood filter of `x` isomorphically onto the
--   neighborhood filter of `proj n x`: `(𝓝 x).map (proj n) = 𝓝 (proj n x)`. A direct
--   consequence of `proj n` being a local homeomorphism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L173-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L173-L175

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul

theorem SphereOddDegree.proj_map_nhds_eq {n : ℕ} (x : Sphere n) :
    Filter.map (proj n) (nhds x) = nhds (proj n x) := by sorry
