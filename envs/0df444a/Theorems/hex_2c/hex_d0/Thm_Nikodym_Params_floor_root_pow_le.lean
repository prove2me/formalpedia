-- Prove2me | Theorems.hex_2c.hex_d0.Thm_Nikodym_Params_floor_root_pow_le
-- name    : Nikodym.Params.floor_root_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:20.576419+00:00
-- url     : https://prove2.me/theorems/2cd0edae-ce56-4ba4-a097-f0801c14f19a
-- title:
--   Params: floor root pow le
-- statement:
--   Blueprint Q01: `⌊q^{1/k}⌋₊ ^ k ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L56-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L56-L66

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.floor_root_pow_le {k : ℕ} (hk : k ≠ 0) :
    ⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ ^ k ≤ q := by sorry
