-- Prove2me | solution 1 for ThreePrimes.norm_S_minor_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:34:17.552876+00:00
-- url     : https://prove2.me/submissions/27d25518-5535-438a-8fb5-4226bf356599

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Theorems.hex_78.hex_38.Thm_ThreePrimes_norm_S_le
import Theorems.hex_c1.hex_94.Thm_ThreePrimes_minor_approx
import Theorems.hex_b5.hex_1d.Thm_ThreePrimes_natLog_two_le
import Theorems.hex_94.hex_3a.Thm_ThreePrimes_TI_le
import Theorems.hex_86.hex_3e.Thm_ThreePrimes_WII_le

section
open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

theorem TI_nonneg {q N U : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U) : 0 ≤ TI q N U := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  unfold TI
  positivity

end ThreePrimes

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {M N P j : ℕ} (hP : 2 ≤ P) (hPN : 2 * P ^ 5 < N)
    (hj : j ∈ minor M N (P ^ 3) P) :
    ‖S N (j / M)‖ ≤ 173 * (1 + Real.log (2 * N)) ^ 3 * N / Real.sqrt P := by
  have hP1 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hP3N : P ^ 3 ≤ N := by
    have : P ^ 3 ≤ P ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨a, q, hPq, hqL, hcop, happrox⟩ := minor_approx hj hP1 hP3N
  have hq2 : 2 ≤ q := by omega
  have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_right q (by positivity)) hqL
  have hN1 : 1 ≤ N := by omega
  have hU : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hUV : P ^ 2 * P ^ 2 ≤ N := by
    have : P ^ 2 * P ^ 2 ≤ P ^ 5 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hS := norm_S_le hq2 hcop happrox hN1 hU hU hUV
  -- real parameters
  have hp2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hn0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpq : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
  have hqn : (q : ℝ) * (P : ℝ) ^ 3 ≤ N := by exact_mod_cast hqL
  have hp5 : 2 * (P : ℝ) ^ 5 < N := by exact_mod_cast hPN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * N) := Real.log_le_log hn0 (by linarith)
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnatlog := natLog_two_le N
  set lam := 1 + Real.log (2 * N) with hlam
  set p : ℝ := (P : ℝ) with hpdef
  set n : ℝ := (N : ℝ) with hndef
  have hp0 : 0 < p := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hlogN' : Real.log n ≤ lam := by linarith
  have hlogN1' : Real.log (n + 1) ≤ lam := by linarith
  have hnatlog' : (Nat.log 2 N : ℝ) + 1 ≤ 2 * lam := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  -- `q ≤ n/p³ ≤ n/p`, `p² ≤ n/p³`, `p⁴ ≤ n/p`
  have hq_le : (q : ℝ) ≤ n / p := by
    rw [le_div_iff₀ hp0]
    have : (q : ℝ) * p ≤ q * p ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hp1 (by norm_num)) (by positivity)
    linarith
  have hp4 : p ^ 4 ≤ n / p := by
    rw [le_div_iff₀ hp0, show p ^ 4 * p = p ^ 5 by ring]
    have : 0 ≤ p ^ 5 := by positivity
    linarith
  have hp2' : p ^ 2 ≤ n / p := (pow_le_pow_right₀ hp1 (by norm_num)).trans hp4
  have hnp : 0 ≤ n / p := by positivity
  -- type I and type II quantities
  have hTI1 : TI q N (P ^ 2) ≤ lam * (32 * (n / p)) := by
    have h := TI_le (p := p) hp0 hpq (by omega) hqN hU (by nlinarith)
    have : (16 * ((P ^ 2 : ℕ) : ℝ) + 8 * q + 8 * N / p) ≤ 32 * (n / p) := by
      push_cast
      rw [mul_div_assoc]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have hTI2 : TI q N (P ^ 2 * P ^ 2) ≤ lam * (32 * (n / p)) := by
    have h := TI_le (p := p) hp0 hpq (by omega) hqN (Nat.one_le_iff_ne_zero.2 (by positivity))
      hUV
    have : (16 * ((P ^ 2 * P ^ 2 : ℕ) : ℝ) + 8 * q + 8 * N / p) ≤ 32 * (n / p) := by
      push_cast
      rw [mul_div_assoc, ← pow_add]
      norm_num
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have hWII : WII q N (P ^ 2) (P ^ 2) ≤ lam * (30 * (n / p)) := by
    have h := WII_le (p := p) hp0 hpq (by omega) hqN hU hU
    have hdiv : n / ((P ^ 2 : ℕ) : ℝ) ≤ n / p := by
      push_cast
      exact div_le_div_of_nonneg_left hn0.le hp0 (by nlinarith)
    have : (8 * (N : ℝ) / p + 16 * N / ((P ^ 2 : ℕ) : ℝ) + 2 * N / ((P ^ 2 : ℕ) : ℝ) + 4 * q) ≤
        30 * (n / p) := by
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  -- the square root
  have hsqrt : Real.sqrt (n * WII q N (P ^ 2) (P ^ 2)) ≤ n * (6 * lam / Real.sqrt p) := by
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    rw [Real.sqrt_le_left (by positivity)]
    calc n * WII q N (P ^ 2) (P ^ 2) ≤ n * (lam * (30 * (n / p))) :=
          mul_le_mul_of_nonneg_left hWII hn0.le
      _ = 30 * lam * n ^ 2 / p := by ring
      _ ≤ 36 * lam ^ 2 * n ^ 2 / p := by
          have h := le_self_pow₀ hlam1 (show 2 ≠ 0 by norm_num)
          have : 30 * lam * n ^ 2 ≤ 36 * lam ^ 2 * n ^ 2 := by nlinarith [sq_nonneg n]
          exact div_le_div_of_nonneg_right this hp0.le
      _ = (n * (6 * lam / Real.sqrt p)) ^ 2 := by rw [mul_pow, div_pow, hsq]; ring
  -- assemble
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hsqp : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left hp0.le]
    exact le_self_pow₀ hp1 (by norm_num)
  have hfinal : ‖S N (j / M)‖ ≤ lam ^ 2 * (161 * (n / p)) + 12 * lam ^ 3 * n / Real.sqrt p := by
    refine hS.trans ?_
    have hV : ((P ^ 2 : ℕ) : ℝ) * Real.log N ≤ lam * (n / p) := by
      push_cast
      exact mul_le_mul hp2' hlogN' hlog0 hnp |>.trans_eq (by ring)
    have hT1 : 4 * Real.log (N + 1) * TI q N (P ^ 2) ≤ 4 * lam * (lam * (32 * (n / p))) := by
      have : 0 ≤ TI q N (P ^ 2) := TI_nonneg (by omega) hU
      have hl1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      gcongr
    have hT2 : Real.log (N + 1) * TI q N (P ^ 2 * P ^ 2) ≤ lam * (lam * (32 * (n / p))) := by
      have : 0 ≤ TI q N (P ^ 2 * P ^ 2) :=
        TI_nonneg (by omega) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have hl1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      gcongr
    have hT3 : ((Nat.log 2 N : ℝ) + 1) * (Real.log N * √(N * WII q N (P ^ 2) (P ^ 2))) ≤
        2 * lam * (lam * (n * (6 * lam / Real.sqrt p))) := by
      gcongr
    have e3 : 2 * lam * (lam * (n * (6 * lam / Real.sqrt p))) =
        12 * lam ^ 3 * n / Real.sqrt p := by ring
    have hlam2 : lam * (n / p) ≤ lam ^ 2 * (n / p) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hlam1 (by norm_num)) hnp
    have e1 : 4 * lam * (lam * (32 * (n / p))) = 128 * (lam ^ 2 * (n / p)) := by ring
    have e2 : lam * (lam * (32 * (n / p))) = 32 * (lam ^ 2 * (n / p)) := by ring
    have e4 : lam ^ 2 * (161 * (n / p)) = 161 * (lam ^ 2 * (n / p)) := by ring
    rw [e4]
    linarith
  refine hfinal.trans ?_
  have h1 : lam ^ 2 * (161 * (n / p)) ≤ 161 * lam ^ 3 * n / Real.sqrt p := by
    have : n / p ≤ n / Real.sqrt p := div_le_div_of_nonneg_left hn0.le hsp hsqp
    have : lam ^ 2 ≤ lam ^ 3 := pow_le_pow_right₀ hlam1 (by norm_num)
    calc lam ^ 2 * (161 * (n / p)) ≤ lam ^ 3 * (161 * (n / Real.sqrt p)) := by gcongr
      _ = 161 * lam ^ 3 * n / Real.sqrt p := by ring
  have h2 : 161 * lam ^ 3 * n / Real.sqrt p + 12 * lam ^ 3 * n / Real.sqrt p =
      173 * lam ^ 3 * n / Real.sqrt p := by ring
  linarith
