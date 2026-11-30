-- Prove2me | Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id
-- name    : SphereOddDegree.isOddMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:07.51605+00:00
-- url     : https://prove2.me/theorems/04f89d6a-f414-4263-8ebc-b11249375b65
-- title:
--   Sphere Odd Degree: is Odd Map id
-- statement:
--   The identity map is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L102-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L102-L105

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.isOddMap_id (n : ℕ) :
    IsOddMap (ContinuousMap.id (Sphere n)) := by sorry
