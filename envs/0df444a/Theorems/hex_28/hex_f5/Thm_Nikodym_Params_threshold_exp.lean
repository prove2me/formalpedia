-- Prove2me | Theorems.hex_28.hex_f5.Thm_Nikodym_Params_threshold_exp
-- name    : Nikodym.Params.threshold_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:18.469683+00:00
-- url     : https://prove2.me/theorems/28f5a4a6-86b9-5e59-b20c-3d6983e8e768
-- title:
--   Params: threshold exp
-- statement:
--   Exponent identity used in the threshold comparison.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L323-L329
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L323-L329

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.threshold_exp {h i : ℕ} (hn : 1 ≤ n) (hih : i ≤ h - 1) :
    ((n * 2 ^ (h - 1) : ℕ) : ℝ) / ((n * 2 ^ i : ℕ) : ℝ) = (2 ^ (h - 1 - i) : ℕ) := by sorry
