-- Prove2me | solution 1 for ShortPathDequant.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:52:09.651528+00:00
-- url     : https://prove2.me/submissions/18e902fc-1904-4a5a-b3c0-671a15eea5ef

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

namespace ShortPathDequant

/-- Binomial term `C(N,k) p^k q^(N-k)`. -/
noncomputable def sp55t (N : ℕ) (p q : ℝ) (k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * q ^ (N - k)

lemma sp55t_nonneg (N : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℕ) : 0 ≤ sp55t N p q k := by
  unfold sp55t; positivity

lemma sp55_step (N k : ℕ) (hk : k < N) (p q : ℝ) :
    sp55t N p q (k + 1) * ((k : ℝ) + 1) * q = sp55t N p q k * ((N : ℝ) - k) * p := by
  have hc : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
    have := Nat.choose_succ_right_eq N k
    have h2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by rw [Nat.cast_sub hk.le]
    rw [← h2]; exact_mod_cast this
  have hNk : N - k = (N - (k + 1)) + 1 := by omega
  simp only [sp55t]
  rw [hNk, pow_succ, pow_succ]
  linear_combination (p ^ k * q ^ (N - (k + 1)) * p * q) * hc

lemma sp55_up (N r : ℕ) (p q : ℝ) (hN : (0 : ℝ) < N) (hp : 0 < p) (hq : 0 < q)
    (hpN : p * N = r) (hqN : q * N = N - r) (k : ℕ) (hk : k < r) (hkN : k < N) : sp55t N p q k ≤ sp55t N p q (k + 1) := by
  have hstep := sp55_step N k hkN p q
  have hk' : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
  have ht := sp55t_nonneg N p q hp.le hq.le k
  have ht1 := sp55t_nonneg N p q hp.le hq.le (k + 1)
  -- (k+1) q ≤ (N-k) p
  have hineq : ((k : ℝ) + 1) * q ≤ ((N : ℝ) - k) * p := by
    have h1 : ((k : ℝ) + 1) * q * N ≤ ((N : ℝ) - k) * p * N := by
      have e1 : ((k : ℝ) + 1) * q * N = ((k : ℝ) + 1) * (N - r) := by rw [mul_assoc, hqN]
      have e2 : ((N : ℝ) - k) * p * N = ((N : ℝ) - k) * r := by rw [mul_assoc, hpN]
      rw [e1, e2]; nlinarith
    exact le_of_mul_le_mul_right h1 hN
  have hpos : 0 < ((k : ℝ) + 1) * q := by positivity
  have : sp55t N p q k * (((k : ℝ) + 1) * q) ≤ sp55t N p q (k + 1) * (((k : ℝ) + 1) * q) := by
    calc sp55t N p q k * (((k : ℝ) + 1) * q) ≤ sp55t N p q k * (((N : ℝ) - k) * p) :=
          mul_le_mul_of_nonneg_left hineq ht
      _ = sp55t N p q (k + 1) * (((k : ℝ) + 1) * q) := by linear_combination -hstep
  exact le_of_mul_le_mul_right this hpos

lemma sp55_down (N r : ℕ) (p q : ℝ) (hN : (0 : ℝ) < N) (hp : 0 < p) (hq : 0 < q)
    (hpN : p * N = r) (hqN : q * N = N - r) (k : ℕ) (hk : r ≤ k) (hkN : k < N) : sp55t N p q (k + 1) ≤ sp55t N p q k := by
  have hstep := sp55_step N k hkN p q
  have hk' : (r : ℝ) ≤ k := by exact_mod_cast hk
  have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
  have ht := sp55t_nonneg N p q hp.le hq.le k
  have hineq : ((N : ℝ) - k) * p ≤ ((k : ℝ) + 1) * q := by
    have h1 : ((N : ℝ) - k) * p * N ≤ ((k : ℝ) + 1) * q * N := by
      have e1 : ((k : ℝ) + 1) * q * N = ((k : ℝ) + 1) * (N - r) := by rw [mul_assoc, hqN]
      have e2 : ((N : ℝ) - k) * p * N = ((N : ℝ) - k) * r := by rw [mul_assoc, hpN]
      rw [e1, e2]
      have hrN : (r : ℝ) ≤ N := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right h1 hN
  have hpos : 0 < ((k : ℝ) + 1) * q := by positivity
  have : sp55t N p q (k + 1) * (((k : ℝ) + 1) * q) ≤ sp55t N p q k * (((k : ℝ) + 1) * q) := by
    calc sp55t N p q (k + 1) * (((k : ℝ) + 1) * q) = sp55t N p q k * (((N : ℝ) - k) * p) := by
          linear_combination hstep
      _ ≤ sp55t N p q k * (((k : ℝ) + 1) * q) := mul_le_mul_of_nonneg_left hineq ht
  exact le_of_mul_le_mul_right this hpos

lemma sp55_climb (N r : ℕ) (p q : ℝ) (hN : (0 : ℝ) < N) (hp : 0 < p) (hq : 0 < q)
    (hpN : p * N = r) (hqN : q * N = N - r) (k : ℕ) : ∀ j : ℕ, k + j ≤ r → k + j ≤ N → sp55t N p q k ≤ sp55t N p q (k + j) := by
  intro j
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro h1 h2
    calc sp55t N p q k ≤ sp55t N p q (k + j) := ih (by omega) (by omega)
      _ ≤ sp55t N p q (k + j + 1) := sp55_up N r p q hN hp hq hpN hqN (k + j) (by omega) (by omega)

lemma sp55_descend (N r : ℕ) (p q : ℝ) (hN : (0 : ℝ) < N) (hp : 0 < p) (hq : 0 < q)
    (hpN : p * N = r) (hqN : q * N = N - r) : ∀ j : ℕ, r + j ≤ N → sp55t N p q (r + j) ≤ sp55t N p q r := by
  intro j
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro h1
    calc sp55t N p q (r + (j + 1)) ≤ sp55t N p q (r + j) :=
        sp55_down N r p q hN hp hq hpN hqN (r + j) (by omega) (by omega)
      _ ≤ sp55t N p q r := ih (by omega)

lemma sp55_mode (N r : ℕ) (p q : ℝ) (hN : (0 : ℝ) < N) (hp : 0 < p) (hq : 0 < q)
    (hpN : p * N = r) (hqN : q * N = N - r) (hrN : r ≤ N) (k : ℕ) (hk : k ≤ N) : sp55t N p q k ≤ sp55t N p q r := by
  rcases le_total k r with hkr | hkr
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkr
    have := sp55_climb N r p q hN hp hq hpN hqN k j (by omega) (by omega)
    rwa [← hj] at this
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkr
    have := sp55_descend N r p q hN hp hq hpN hqN j (by omega)
    rwa [← hj] at this

lemma sp55_key (N r : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (hpN : p * N = r) (hrN : r ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * h p) * (p ^ r * (1 - p) ^ (N - r)) = 1 := by
  have hq : 0 < 1 - p := by linarith
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have e1 : p ^ r = Real.exp (r * Real.log p) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  have e2 : (1 - p) ^ (N - r) = Real.exp (((N - r : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
  simp only [h, Real.binEntropy, Real.log_inv]
  rw [Nat.cast_sub hrN, ← hpN]
  field_simp
  ring

end ShortPathDequant

open MeasureTheory ProbabilityTheory Finset ShortPathDequant
open scoped ENNReal

theorem solution (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ N) :
    (2 : ℝ) ^ (N * h (r / N)) / (N + 1) ≤ (N.choose r : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N + 1 := by linarith
  rw [div_le_iff₀ hN1]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [h]
  rcases eq_or_lt_of_le hr with rfl | hrN
  · simp [h, div_self hN'.ne']
  set p : ℝ := (r : ℝ) / N with hpdef
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrN' : (r : ℝ) < N := by exact_mod_cast hrN
  have hp : 0 < p := div_pos hr0' hN'
  have hp1 : p < 1 := (div_lt_one hN').2 hrN'
  have hpN : p * N = r := by rw [hpdef]; field_simp
  have hqN : (1 - p) * N = N - r := by rw [sub_mul, hpN, one_mul]
  have hq : 0 < 1 - p := by linarith
  have hkey := sp55_key N r p hp hp1 hpN hr
  -- the binomial terms sum to one and the r-th term is the largest
  have hsum : ∑ k ∈ Finset.range (N + 1), sp55t N p (1 - p) k = 1 := by
    calc ∑ k ∈ Finset.range (N + 1), sp55t N p (1 - p) k
        = ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by simp only [sp55t]; ring
      _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hle : ∑ k ∈ Finset.range (N + 1), sp55t N p (1 - p) k ≤
      ∑ _k ∈ Finset.range (N + 1), sp55t N p (1 - p) r :=
    Finset.sum_le_sum fun k hk =>
      sp55_mode N r p (1 - p) hN' hp hq hpN hqN hr k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hpos : 0 < p ^ r * (1 - p) ^ (N - r) := by positivity
  have h2pos : (0 : ℝ) < 2 ^ ((N : ℝ) * h p) := by positivity
  simp only [sp55t] at hle
  push_cast at hle
  -- 2^(N h) = 1 / (p^r q^(N-r)) and (N+1) C p^r q^(N-r) ≥ 1
  have : (2 : ℝ) ^ ((N : ℝ) * h p) * (p ^ r * (1 - p) ^ (N - r)) ≤
      (N.choose r : ℝ) * (N + 1) * (p ^ r * (1 - p) ^ (N - r)) := by
    rw [hkey]; nlinarith
  exact le_of_mul_le_mul_right this hpos
