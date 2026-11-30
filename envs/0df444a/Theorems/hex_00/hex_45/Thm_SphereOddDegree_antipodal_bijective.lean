-- Prove2me | Theorems.hex_00.hex_45.Thm_SphereOddDegree_antipodal_bijective
-- name    : SphereOddDegree.antipodal_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:14:52.043328+00:00
-- url     : https://prove2.me/theorems/0045a659-28a0-4c16-9a94-ec87feeec60f
-- title:
--   Sphere Odd Degree: antipodal bijective
-- statement:
--   The antipodal map is bijective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L82-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L82-L84

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_bijective (n : ℕ) :
    Function.Bijective (antipodal n : Sphere n → Sphere n) := by sorry
