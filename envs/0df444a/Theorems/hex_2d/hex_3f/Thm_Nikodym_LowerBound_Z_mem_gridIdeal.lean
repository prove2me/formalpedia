-- Prove2me | Theorems.hex_2d.hex_3f.Thm_Nikodym_LowerBound_Z_mem_gridIdeal
-- name    : Nikodym.LowerBound.Z_mem_gridIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:43.420339+00:00
-- url     : https://prove2.me/theorems/2d3f3c8e-2f0e-55fe-972b-d5d931099694
-- title:
--   Lower Bound: Z mem grid Ideal
-- statement:
--   Blueprint G01: `Z i ∈ J`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L60-L61
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L60-L61

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.Z_mem_gridIdeal (g : Fin d → Polynomial K) (i : Fin d) : Z g i ∈ gridIdeal g := by sorry
