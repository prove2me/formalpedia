-- Prove2me | Theorems.hex_3b.hex_a6.Thm_Nikodym_Params_Q_pow_mul_exp
-- name    : Nikodym.Params.Q_pow_mul_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:29:51.948213+00:00
-- url     : https://prove2.me/theorems/3ba6801e-8af6-5330-a55a-830d32c3ac7a
-- title:
--   Params: Q pow mul exp
-- statement:
--   Rewrite `Q j ^ (n * 2 ^ i)` by splitting the exponent.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L155-L162
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L155-L162

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_pow_mul_exp {i j : ℕ} (hji : j ≤ i) :
    Q n q j ^ (n * 2 ^ i) = (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j)) := by sorry
