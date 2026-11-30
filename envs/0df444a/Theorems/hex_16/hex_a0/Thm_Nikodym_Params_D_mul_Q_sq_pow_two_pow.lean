-- Prove2me | Theorems.hex_16.hex_a0.Thm_Nikodym_Params_D_mul_Q_sq_pow_two_pow
-- name    : Nikodym.Params.D_mul_Q_sq_pow_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:00.102338+00:00
-- url     : https://prove2.me/theorems/16a0d48a-7c67-52ec-b49a-627dfcfa0a86
-- title:
--   Params: D mul Q sq pow two pow
-- statement:
--   Blueprint Q01: raising `(D i * Q i ^ 2) ^ n ≤ q` to the `2^i`-th power.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L165-L189
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L165-L189

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_mul_Q_sq_pow_two_pow (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) ≤ q ^ (2 ^ i) := by sorry
