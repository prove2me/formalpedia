-- Prove2me | Theorems.hex_34.hex_00.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt
-- name    : Nikodym.LowerBound.ringKrullDim_quotient_add_one_le_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:21.200843+00:00
-- url     : https://prove2.me/theorems/340046d2-5a30-5386-952e-de63fa9ffdf8
-- title:
--   Lower Bound: ring Krull Dim quotient add one le of lt
-- statement:
--   Blueprint A01: **strict inclusion of primes strictly decreases the quotient dimension**
--   (in any commutative ring, for `I` prime).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L301-L309
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L301-L309

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R : Type*} [CommRing R]

theorem Nikodym.LowerBound.ringKrullDim_quotient_add_one_le_of_lt {I J : Ideal R} [I.IsPrime] (h : I < J) :
    ringKrullDim (R ⧸ J) + 1 ≤ ringKrullDim (R ⧸ I) := by sorry
