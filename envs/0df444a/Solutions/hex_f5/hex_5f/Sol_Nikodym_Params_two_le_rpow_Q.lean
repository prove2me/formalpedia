-- Prove2me | solution 1 for Nikodym.Params.two_le_rpow_Q
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:49:04.866133+00:00
-- url     : https://prove2.me/submissions/16155fd3-3789-45c9-93f4-f1ea98abc9d2

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem solution {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < (n:ℝ) * 2 ^ i := by positivity
  -- q ≥ 2^(n 2^i) since i ≤ h-1
  have hexp : n * 2 ^ i ≤ n * 2 ^ (h - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hih)
  have hq2 : (2:ℝ) ^ (n * 2 ^ i) ≤ q := by
    have : 2 ^ (n * 2 ^ i) ≤ q := le_trans (Nat.pow_le_pow_right (by norm_num) hexp) hq
    exact_mod_cast this
  have key : ((2:ℝ) ^ (n * 2 ^ i)) ^ (1 / ((n : ℝ) * 2 ^ i)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [mul_one_div_cancel hpos.ne', Real.rpow_one]
  calc (2:ℝ) = ((2:ℝ) ^ (n * 2 ^ i)) ^ (1 / ((n : ℝ) * 2 ^ i)) := key.symm
    _ ≤ (q:ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) :=
      Real.rpow_le_rpow (by positivity) hq2 (by positivity)
