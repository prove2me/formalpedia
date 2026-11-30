-- Prove2me | Theorems.hex_39.hex_5b.Thm_Nikodym_Params_Q_ge_half_rpow
-- name    : Nikodym.Params.Q_ge_half_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:30.595494+00:00
-- url     : https://prove2.me/theorems/395b14a2-034a-4ef9-8ae3-b7a7559bafef
-- title:
--   Params: Q ge half rpow
-- statement:
--   Blueprint Q02: `q^{1/(n 2^i)} / 2 ≤ Q i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L388-L391
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L388-L391

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_ge_half_rpow {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2 ≤ (Q n q i : ℝ) := by sorry
