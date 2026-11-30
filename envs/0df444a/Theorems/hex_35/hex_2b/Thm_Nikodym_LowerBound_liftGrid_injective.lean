-- Prove2me | Theorems.hex_35.hex_2b.Thm_Nikodym_LowerBound_liftGrid_injective
-- name    : Nikodym.LowerBound.liftGrid_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:33.44883+00:00
-- url     : https://prove2.me/theorems/352b8160-71f0-5f89-a9bd-0e47cefd24f8
-- title:
--   Lower Bound: lift Grid injective
-- statement:
--   Blueprint G02: the embedding `x ↦ ι ∘ x` of the grid `F ^ d` into `K ^ d` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L177-L179
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L177-L179

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
omit [Fintype F]
variable (K)

theorem Nikodym.LowerBound.liftGrid_injective :
    Function.Injective (fun x : Fin d → F ↦ fun i ↦ algebraMap F K (x i)) := by sorry
