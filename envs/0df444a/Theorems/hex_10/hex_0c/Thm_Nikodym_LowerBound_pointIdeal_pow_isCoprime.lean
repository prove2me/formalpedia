-- Prove2me | Theorems.hex_10.hex_0c.Thm_Nikodym_LowerBound_pointIdeal_pow_isCoprime
-- name    : Nikodym.LowerBound.pointIdeal_pow_isCoprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:02.860471+00:00
-- url     : https://prove2.me/theorems/100cd928-549f-5d6d-a9a8-07f98b595070
-- title:
--   Lower Bound: point Ideal pow is Coprime
-- statement:
--   Blueprint G02: powers of the point ideals of two distinct points are coprime.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L59-L61
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L59-L61

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_pow_isCoprime (hxy : x ≠ y) (r s : ℕ) :
    IsCoprime (pointIdeal x ^ r) (pointIdeal y ^ s) := by sorry
