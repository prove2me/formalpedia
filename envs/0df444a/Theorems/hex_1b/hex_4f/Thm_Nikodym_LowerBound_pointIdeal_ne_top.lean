-- Prove2me | Theorems.hex_1b.hex_4f.Thm_Nikodym_LowerBound_pointIdeal_ne_top
-- name    : Nikodym.LowerBound.pointIdeal_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:21.686429+00:00
-- url     : https://prove2.me/theorems/1b4fc384-ae6a-4579-aaa8-6e8f1b0af064
-- title:
--   Lower Bound: point Ideal ne top
-- statement:
--   Blueprint F03: `𝔪ₓ` is a proper ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L66-L67
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L66-L67

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_ne_top (x : Fin d → K) : pointIdeal x ≠ ⊤ := by sorry
