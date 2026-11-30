-- Prove2me | Theorems.hex_10.hex_12.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_of_eq_one_or_neg_one
-- name    : SphereOddDegree.intCast_zmodTwo_eq_one_of_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:53:32.02506+00:00
-- url     : https://prove2.me/theorems/101247ab-f739-569c-a6a6-f0dc51a9c0ee
-- title:
--   Sphere Odd Degree: int Cast zmod Two eq one of eq one or neg one
-- statement:
--   **Conversion-free corollary.** Any integer that is `1` or `-1` reduces to `1`
--   in `ZMod 2`. This applies directly to `±1` degrees (homeomorphisms, the antipodal
--   map) without going through `Odd`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L71-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L71-L73

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.intCast_zmodTwo_eq_one_of_eq_one_or_neg_one {z : ℤ}
    (h : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by sorry
