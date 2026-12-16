-- Prove2me | solution 1 for Gabric2026.lower_bound_small_ineq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:17:18.253373+00:00
-- url     : https://prove2.me/submissions/688c464a-1ef5-4256-aab6-8f907b218113

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
namespace Gabric2026


theorem _root_.solution (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < 4 * (k - 1)) :
    Real.log 2 / (Real.log 2 + (4 : ℝ) ^ ((2 : ℝ) / 3)) * (Real.log (k.factorial : ℝ) + B k n)
      ≤ Real.log (k.factorial : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  set K : ℝ := (k:ℝ) - 1 with hK
  have hK0 : 0 ≤ K := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hn' : (n:ℝ) ≤ 4 * K := by
    have h2 : (n:ℝ) < ((4*(k-1) : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub hk1] at h2
    linarith
  have hB : B k n ≤ (4:ℝ)^((2:ℝ)/3) * K := by
    unfold B
    rw [← hK]
    have h1 : (n:ℝ)^((2:ℝ)/3) ≤ (4*K)^((2:ℝ)/3) :=
      Real.rpow_le_rpow (by positivity) hn' (by norm_num)
    rw [Real.mul_rpow (by norm_num) hK0] at h1
    calc K^((1:ℝ)/3) * (n:ℝ)^((2:ℝ)/3)
        ≤ K^((1:ℝ)/3) * ((4:ℝ)^((2:ℝ)/3) * K^((2:ℝ)/3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4:ℝ)^((2:ℝ)/3) * (K^((1:ℝ)/3) * K^((2:ℝ)/3)) := by ring
      _ = (4:ℝ)^((2:ℝ)/3) * K := by
          rw [← Real.rpow_add' hK0 (by norm_num)]; norm_num
  have hf : ∀ j : ℕ, 2^j ≤ (j+1).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.factorial_succ, pow_succ]; nlinarith
  have hfk : 2^(k-1) ≤ k.factorial := by
    have := hf (k-1); rwa [Nat.sub_add_cancel hk1] at this
  have hL : K * Real.log 2 ≤ Real.log (k.factorial : ℝ) := by
    have hpos : (0:ℝ) < 2^(k-1) := by positivity
    have hle : ((2:ℝ))^(k-1) ≤ (k.factorial : ℝ) := by exact_mod_cast hfk
    have := Real.log_le_log hpos hle
    rw [Real.log_pow] at this
    have hc : ((k-1 : ℕ) : ℝ) = K := by rw [Nat.cast_sub hk1]; simp [hK]
    rw [hc] at this
    exact this
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < (4:ℝ)^((2:ℝ)/3) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hB hc.le
  have h2 := mul_le_mul_of_nonneg_left hL hd.le
  nlinarith [h1, h2]

end Gabric2026

