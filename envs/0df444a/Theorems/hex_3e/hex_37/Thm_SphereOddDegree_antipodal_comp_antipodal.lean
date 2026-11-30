-- Prove2me | Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
-- name    : SphereOddDegree.antipodal_comp_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:14:01.322809+00:00
-- url     : https://prove2.me/theorems/3e37a26b-62b6-4620-9f9a-34bfe30ec251
-- title:
--   Sphere Odd Degree: antipodal comp antipodal
-- statement:
--   The antipodal map composed with itself is the identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L56-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L56-L59

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_comp_antipodal (n : ℕ) :
    (antipodal n).comp (antipodal n) = ContinuousMap.id (Sphere n) := by sorry
