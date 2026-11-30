-- Prove2me | Theorems.hex_3b.hex_29.Thm_Nikodym_LowerBound_pointIdeal_pow_surjective
-- name    : Nikodym.LowerBound.pointIdeal_pow_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:48.309752+00:00
-- url     : https://prove2.me/theorems/3b29ae08-f71c-4c07-a7f0-77f222cfa479
-- title:
--   Lower Bound: point Ideal pow surjective
-- statement:
--   Blueprint G02: the map `P_d → ∏ i, P_d ⧸ 𝔪_{x i} ^ r` is surjective for pairwise distinct
--   points `x i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L88-L92
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L88-L92

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_pow_surjective (hx : Function.Injective x) (r : ℕ) :
    Function.Surjective (RingHom.pi fun i ↦ Ideal.Quotient.mk (pointIdeal (x i) ^ r)) := by sorry
