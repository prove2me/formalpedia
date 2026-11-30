-- Prove2me | Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal
-- name    : Nikodym.LowerBound.pointIdeal_isMaximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:11.714491+00:00
-- url     : https://prove2.me/theorems/4141c93c-5af7-49e7-a4ee-8a428db37f03
-- title:
--   Lower Bound: point Ideal is Maximal
-- statement:
--   Blueprint F03: `𝔪ₓ` is a maximal ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L62-L63
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L62-L63

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_isMaximal (x : Fin d → K) : (pointIdeal x).IsMaximal := by sorry
