-- Prove2me | Theorems.hex_08.hex_47.Thm_SphereOddDegree_even_of_intCast_zmodTwo_eq_zero
-- name    : SphereOddDegree.even_of_intCast_zmodTwo_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:16.849309+00:00
-- url     : https://prove2.me/theorems/0847ea79-5138-5f1f-b037-2eaea3ddbd28
-- title:
--   Sphere Odd Degree: even of int Cast zmod Two eq zero
-- statement:
--   An integer reducing to `0` is even.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L51-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L51-L52

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.even_of_intCast_zmodTwo_eq_zero {z : ℤ} (h : (z : ZMod 2) = 0) : Even z := by sorry
