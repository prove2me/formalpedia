-- Prove2me | Theorems.hex_06.hex_a2.Thm_Nikodym_LowerBound_ringKrullDim_le_of_isIntegral
-- name    : Nikodym.LowerBound.ringKrullDim_le_of_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:01:38.188683+00:00
-- url     : https://prove2.me/theorems/06a29764-98c6-56c4-bdd0-a60e449c34c9
-- title:
--   Lower Bound: ring Krull Dim le of is Integral
-- statement:
--   Blueprint A01 (1): the Krull dimension does not go up along an integral extension.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L50-L52
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L50-L52

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.ringKrullDim_le_of_isIntegral [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by sorry
