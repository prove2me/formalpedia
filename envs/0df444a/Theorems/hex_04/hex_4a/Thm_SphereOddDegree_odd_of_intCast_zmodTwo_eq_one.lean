-- Prove2me | Theorems.hex_04.hex_4a.Thm_SphereOddDegree_odd_of_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.odd_of_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:15.995851+00:00
-- url     : https://prove2.me/theorems/044af652-fffa-597c-8344-fcb7c1c3b0e9
-- title:
--   Sphere Odd Degree: odd of int Cast zmod Two eq one
-- statement:
--   Backward direction of the parity bridge: an integer reducing to `1` is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L43-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L43-L44

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.odd_of_intCast_zmodTwo_eq_one {z : ℤ} (h : (z : ZMod 2) = 1) : Odd z := by sorry
