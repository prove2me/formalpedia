-- Prove2me | solution 1 for NUS.one_sub_pow_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:32:36.278678+00:00
-- url     : https://prove2.me/submissions/af1d6779-7015-4df1-9c5b-5baba420df95

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (1 - θ) ^ d ≤ 1 / (1 + θ * d) := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have hpos : (0 : ℝ) < 1 + θ * n := by positivity
    have hpos' : (0 : ℝ) < 1 + θ * (n + 1 : ℕ) := by positivity
    calc (1 - θ) ^ (n + 1) = (1 - θ) ^ n * (1 - θ) := pow_succ _ _
      _ ≤ (1 / (1 + θ * n)) * (1 - θ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 / (1 + θ * (n + 1 : ℕ)) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos hpos']
          push_cast
          nlinarith [sq_nonneg θ]
end NUS
