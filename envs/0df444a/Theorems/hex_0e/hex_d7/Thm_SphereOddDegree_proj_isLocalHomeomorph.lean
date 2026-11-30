-- Prove2me | Theorems.hex_0e.hex_d7.Thm_SphereOddDegree_proj_isLocalHomeomorph
-- name    : SphereOddDegree.proj_isLocalHomeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:23.719807+00:00
-- url     : https://prove2.me/theorems/0ed7df35-2f8c-5c6d-9559-2966704c849c
-- title:
--   Sphere Odd Degree: proj is Local Homeomorph
-- statement:
--   The projection `proj n` is a local homeomorphism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L161-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L161-L163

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

theorem SphereOddDegree.proj_isLocalHomeomorph (n : ℕ) :
    IsLocalHomeomorph (proj n : Sphere n → RP n) := by sorry
