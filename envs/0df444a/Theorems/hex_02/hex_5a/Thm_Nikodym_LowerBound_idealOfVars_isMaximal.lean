-- Prove2me | Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal
-- name    : Nikodym.LowerBound.idealOfVars_isMaximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:06:24.457207+00:00
-- url     : https://prove2.me/theorems/025a64af-8224-51b6-9c97-e858231d46fe
-- title:
--   Lower Bound: ideal Of Vars is Maximal
-- statement:
--   The ideal of the origin `𝔪 = idealOfVars (Fin d) K` is maximal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L100-L101
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L100-L101

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.idealOfVars_isMaximal : (idealOfVars (Fin d) K).IsMaximal := by sorry
