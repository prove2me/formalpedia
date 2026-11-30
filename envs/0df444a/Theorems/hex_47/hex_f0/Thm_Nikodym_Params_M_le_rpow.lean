-- Prove2me | Theorems.hex_47.hex_f0.Thm_Nikodym_Params_M_le_rpow
-- name    : Nikodym.Params.M_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:46.306403+00:00
-- url     : https://prove2.me/theorems/47f0964c-3c4c-45c0-bcfc-81a7fb3da023
-- title:
--   Params: M le rpow
-- statement:
--   Blueprint Q02: `M ≤ q^{1/n}`. Does not need the threshold.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L400-L401
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L400-L401

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.M_le_rpow : (M n q : ℝ) ≤ (q : ℝ) ^ (1 / (n : ℝ)) := by sorry
