-- Prove2me | Theorems.hex_18.hex_28.Thm_Nikodym_LowerBound_pointIdeal_pow_pairwise_isCoprime
-- name    : Nikodym.LowerBound.pointIdeal_pow_pairwise_isCoprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:02.745244+00:00
-- url     : https://prove2.me/theorems/18288c3a-fd58-5206-8428-42f3ca540530
-- title:
--   Lower Bound: point Ideal pow pairwise is Coprime
-- statement:
--   Blueprint G02: for pairwise distinct points `x i`, the ideals `𝔪_{x i} ^ r` are pairwise
--   coprime.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L74-L76
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L74-L76

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
omit [Finite ι]

theorem Nikodym.LowerBound.pointIdeal_pow_pairwise_isCoprime (hx : Function.Injective x) (r : ℕ) :
    Pairwise fun i j ↦ IsCoprime (pointIdeal (x i) ^ r) (pointIdeal (x j) ^ r) := by sorry
