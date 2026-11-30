-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_neg_corr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:58.298133+00:00
-- url     : https://prove2.me/submissions/cc515990-5628-4205-8651-f57a61843a5d

import Theorems.hex_5d.hex_e7.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_cross
import Theorems.hex_90.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_mean

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W W' : Finset α) (hW : W ⊆ U) (hW' : W' ⊆ U)
    (hd : Disjoint W W') (m : ℕ) (hm : m ≤ U.card) (hN : 2 ≤ U.card) :
    (∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) * (R ∩ W').card) / (U.card.choose m : ℝ) ≤
      ((∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ)) / (U.card.choose m : ℝ)) *
        ((∑ R ∈ U.powersetCard m, ((R ∩ W').card : ℝ)) / (U.card.choose m : ℝ)) := by
  have hx := sample_hits_cross U W W' hW hW' hd m
  have h1 := sample_hits_mean U W hW m
  have h1' := sample_hits_mean U W' hW' m
  have hc : ∀ k : ℕ, (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.cast_sub hk, Nat.cast_one]
  set T : ℝ := (U.card.choose m : ℝ) with hT
  set N : ℝ := (U.card : ℝ) with hNdef
  set S12 : ℝ := ∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) * (R ∩ W').card with hS12
  set S1 : ℝ := ∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) with hS1
  set S1' : ℝ := ∑ R ∈ U.powersetCard m, ((R ∩ W').card : ℝ) with hS1'
  have hTpos : 0 < T := by rw [hT]; exact_mod_cast Nat.choose_pos hm
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have hmN : (m : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hm
  have ex : S12 * (N * (N - 1)) = m * (m - 1) * (W.card * W'.card) * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hx
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    rw [hc U.card, hc m] at this
    exact this
  have e1 : S1 * N = m * W.card * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    exact this
  have e1' : S1' * N = m * W'.card * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1'
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    exact this
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  have eS12 : S12 = m * (m - 1) * (W.card * W'.card) * T / (N * (N - 1)) := by
    field_simp; linarith
  have eS1 : S1 = m * W.card * T / N := by field_simp; linarith
  have eS1' : S1' = m * W'.card * T / N := by field_simp; linarith
  rw [eS12, eS1, eS1']
  have hNpos : 0 < N := by linarith
  have hN1pos : 0 < N - 1 := by linarith
  have hw : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hw' : (0 : ℝ) ≤ W'.card := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : (m : ℝ) * (m - 1) / (N * (N - 1)) ≤ m * m / (N * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hm0 hNpos.le) (sub_nonneg.mpr hmN)]
  have lhs : (m : ℝ) * (m - 1) * (W.card * W'.card) * T / (N * (N - 1)) / T =
      (m : ℝ) * (m - 1) / (N * (N - 1)) * (W.card * W'.card) := by
    field_simp
  have rhs : (m : ℝ) * W.card * T / N / T * ((m : ℝ) * W'.card * T / N / T) =
      (m : ℝ) * m / (N * N) * (W.card * W'.card) := by
    field_simp
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_right key (by positivity)
