-- Prove2me | solution 2 for Nikodym.Params.two_le_rpow_Q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:20.042988+00:00
-- url     : https://prove2.me/submissions/bf0bf3d5-90ab-40a6-8649-39288bb1ff29

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_5d.hex_6e.Thm_Nikodym_Params_Q_exp_inv
import Theorems.hex_28.hex_f5.Thm_Nikodym_Params_threshold_exp

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := by
  have := hh
  have := hi
  have hbase : (2 : ℝ) ^ (n * 2 ^ (h - 1)) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ (2 : ℝ) ^ (n * 2 ^ (h - 1)) := by positivity
  have hexp : 0 ≤ 1 / ((n : ℝ) * 2 ^ i) := by positivity
  have h1 : 1 ≤ 2 ^ (h - 1 - i) := Nat.one_le_two_pow
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (2 : ℝ) ^ (2 ^ (h - 1 - i)) := pow_le_pow_right₀ one_le_two h1
    _ = (2 : ℝ) ^ (((n * 2 ^ (h - 1) : ℕ) : ℝ) / ((n * 2 ^ i : ℕ) : ℝ)) := by
        rw [threshold_exp hn hih, rpow_natCast]
    _ = ((2 : ℝ) ^ ((n * 2 ^ (h - 1) : ℕ) : ℝ)) ^
          (((n * 2 ^ i : ℕ) : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = ((2 : ℝ) ^ (n * 2 ^ (h - 1))) ^ (1 / ((n : ℝ) * 2 ^ i)) := by
        rw [rpow_natCast, Q_exp_inv]
    _ ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := rpow_le_rpow hnonneg hbase hexp
end Nikodym.Params
