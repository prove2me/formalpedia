-- Prove2me | Theorems.hex_2a.hex_7d.Thm_Nikodym_LowerBound_X_sub_C_mem_pointIdeal
-- name    : Nikodym.LowerBound.X_sub_C_mem_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:26.606474+00:00
-- url     : https://prove2.me/theorems/2a7de6c4-dc67-5391-ac9f-a7bce1b3e374
-- title:
--   Lower Bound: X sub C mem point Ideal
-- statement:
--   Blueprint F03: the linear forms `X i - x i` lie in `𝔪ₓ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L74-L76
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L74-L76

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.X_sub_C_mem_pointIdeal (x : Fin d → K) (i : Fin d) :
    (X i - C (x i) : MvPolynomial (Fin d) K) ∈ pointIdeal x := by sorry
