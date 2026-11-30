-- Prove2me | Theorems.hex_0c.hex_0c.Thm_Nikodym_Params_M_pow_le
-- name    : Nikodym.Params.M_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:29:09.685123+00:00
-- url     : https://prove2.me/theorems/0c0c0d19-3090-5c90-ad50-ef1174084185
-- title:
--   Params: M pow le
-- statement:
--   Blueprint Q01: `M ^ n ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L114-L116
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L114-L116

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.M_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) : M n q ^ n ≤ q := by sorry
