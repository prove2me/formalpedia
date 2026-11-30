-- Prove2me | Theorems.hex_0c.hex_a5.Thm_SphereOddDegree_intCast_zmodTwo_eq_zero_or_one
-- name    : SphereOddDegree.intCast_zmodTwo_eq_zero_or_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:21.002779+00:00
-- url     : https://prove2.me/theorems/0ca5e927-4ac3-5a45-9f31-caa0f623718e
-- title:
--   Sphere Odd Degree: int Cast zmod Two eq zero or one
-- statement:
--   The mod-2 reduction of any integer is either `0` or `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L55-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L55-L59

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.intCast_zmodTwo_eq_zero_or_one (z : ℤ) :
    (z : ZMod 2) = 0 ∨ (z : ZMod 2) = 1 := by sorry
