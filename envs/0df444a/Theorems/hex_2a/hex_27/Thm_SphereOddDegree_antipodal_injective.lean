-- Prove2me | Theorems.hex_2a.hex_27.Thm_SphereOddDegree_antipodal_injective
-- name    : SphereOddDegree.antipodal_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:43.480512+00:00
-- url     : https://prove2.me/theorems/2a279617-aa97-4085-91a5-e0af2030d0dc
-- title:
--   Sphere Odd Degree: antipodal injective
-- statement:
--   The antipodal map is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L87-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L87-L89

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_injective (n : ℕ) :
    Function.Injective (antipodal n : Sphere n → Sphere n) := by sorry
