-- Prove2me | Theorems.hex_13.hex_02.Thm_Nikodym_LowerBound_pointIdeal_sup_eq_top
-- name    : Nikodym.LowerBound.pointIdeal_sup_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:50.883563+00:00
-- url     : https://prove2.me/theorems/13028877-4d60-5ddf-b28f-a3c5138aa12b
-- title:
--   Lower Bound: point Ideal sup eq top
-- statement:
--   Blueprint G02: the point ideals of two distinct points are comaximal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L41-L51
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L41-L51

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_sup_eq_top (hxy : x ≠ y) : pointIdeal x ⊔ pointIdeal y = ⊤ := by sorry
