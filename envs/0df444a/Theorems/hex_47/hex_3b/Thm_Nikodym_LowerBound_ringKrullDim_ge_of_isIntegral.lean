-- Prove2me | Theorems.hex_47.hex_3b.Thm_Nikodym_LowerBound_ringKrullDim_ge_of_isIntegral
-- name    : Nikodym.LowerBound.ringKrullDim_ge_of_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:17.603133+00:00
-- url     : https://prove2.me/theorems/473b68f3-14fc-5b0d-ad7d-e5056fa94049
-- title:
--   Lower Bound: ring Krull Dim ge of is Integral
-- statement:
--   Blueprint A01 (1): the Krull dimension does not go down along an integral extension with
--   injective structure map (lying over + going up).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L86-L91
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L86-L91

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.ringKrullDim_ge_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R ≤ ringKrullDim S := by sorry
