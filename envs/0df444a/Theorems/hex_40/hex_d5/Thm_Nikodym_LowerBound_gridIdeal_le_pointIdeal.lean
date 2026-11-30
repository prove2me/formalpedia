-- Prove2me | Theorems.hex_40.hex_d5.Thm_Nikodym_LowerBound_gridIdeal_le_pointIdeal
-- name    : Nikodym.LowerBound.gridIdeal_le_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:36:16.25826+00:00
-- url     : https://prove2.me/theorems/40d5f555-ed83-5399-a488-ade3f8ec4e32
-- title:
--   Lower Bound: grid Ideal le point Ideal
-- statement:
--   Blueprint G02: the grid ideal is contained in the point ideal of every grid point.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L163-L167
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L163-L167

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.gridIdeal_le_pointIdeal (x : Fin d → F) :
    gridIdeal (fun _ ↦ gridPoly F K) ≤ pointIdeal (fun i ↦ algebraMap F K (x i)) := by sorry
