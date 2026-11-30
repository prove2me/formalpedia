-- Prove2me | Theorems.hex_23.hex_ab.Thm_SphereOddDegree_antipodal_surjective
-- name    : SphereOddDegree.antipodal_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:43.262536+00:00
-- url     : https://prove2.me/theorems/23ab6501-678c-4618-b44e-7340a8a03182
-- title:
--   Sphere Odd Degree: antipodal surjective
-- statement:
--   The antipodal map is surjective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L92-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L92-L94

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_surjective (n : ℕ) :
    Function.Surjective (antipodal n : Sphere n → Sphere n) := by sorry
