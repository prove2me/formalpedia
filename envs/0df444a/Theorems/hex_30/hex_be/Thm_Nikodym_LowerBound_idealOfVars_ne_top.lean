-- Prove2me | Theorems.hex_30.hex_be.Thm_Nikodym_LowerBound_idealOfVars_ne_top
-- name    : Nikodym.LowerBound.idealOfVars_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:38.57805+00:00
-- url     : https://prove2.me/theorems/30be4840-87d9-5a97-bdd0-b3dd6a47ba0c
-- title:
--   Lower Bound: ideal Of Vars ne top
-- statement:
--   The ideal of the origin is proper.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L104-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L104-L105

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.idealOfVars_ne_top : idealOfVars (Fin d) K ≠ ⊤ := by sorry
