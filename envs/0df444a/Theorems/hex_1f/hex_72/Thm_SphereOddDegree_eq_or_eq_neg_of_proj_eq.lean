-- Prove2me | Theorems.hex_1f.hex_72.Thm_SphereOddDegree_eq_or_eq_neg_of_proj_eq
-- name    : SphereOddDegree.eq_or_eq_neg_of_proj_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:09.006839+00:00
-- url     : https://prove2.me/theorems/1f72747a-49e2-56ab-af4d-f8456f928d61
-- title:
--   Sphere Odd Degree: eq or eq neg of proj eq
-- statement:
--   If two sphere points have the same image under `proj n`, then they are equal
--   or antipodal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L375-L377
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L375-L377

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.eq_or_eq_neg_of_proj_eq {n : ℕ} {x y : Sphere n}
    (h : proj n y = proj n x) : y = x ∨ y = -x := by sorry
