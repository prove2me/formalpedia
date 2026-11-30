-- Prove2me | Theorems.hex_30.hex_ea.Thm_Nikodym_Params_two_le_Q
-- name    : Nikodym.Params.two_le_Q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:02.066428+00:00
-- url     : https://prove2.me/theorems/30eadec3-abbf-5b49-8015-80ae3c2310b5
-- title:
--   Params: two le Q
-- statement:
--   Blueprint Q02: `2 ≤ Q i` for `1 ≤ i ≤ h-1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L377-L380
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L377-L380

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.two_le_Q {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    2 ≤ Q n q i := by sorry
