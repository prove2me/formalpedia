-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_miss_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:08:38.584134+00:00
-- url     : https://prove2.me/submissions/680b3f2f-fbe2-49e5-8080-4cf0ae0f36af

import Theorems.hex_90.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_mean
import Theorems.hex_b9.hex_b9.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_variance

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m ≤ U.card) (hN : 2 ≤ U.card) (hm1 : 1 ≤ m) (hw1 : 1 ≤ W.card) :
    (((U.powersetCard m).filter (fun R => R ∩ W = ∅)).card : ℝ) / (U.card.choose m : ℝ) ≤
      ((U.card : ℝ) - W.card) * ((U.card : ℝ) - m) / ((m : ℝ) * W.card * ((U.card : ℝ) - 1)) := by
  have h1 := sample_hits_mean U W hW m
  have hvar := sample_hits_variance U W hW m hm hN
  set P := U.powersetCard m with hP
  set Z := P.filter (fun R => R ∩ W = ∅) with hZ
  set T : ℝ := (U.card.choose m : ℝ) with hT
  set N : ℝ := (U.card : ℝ) with hNdef
  set w : ℝ := (W.card : ℝ) with hw
  set S1 : ℝ := ∑ R ∈ P, ((R ∩ W).card : ℝ) with hS1
  set S2 : ℝ := ∑ R ∈ P, ((R ∩ W).card : ℝ) ^ 2 with hS2
  have hTpos : 0 < T := by rw [hT]; exact_mod_cast Nat.choose_pos hm
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hw1' : (1 : ℝ) ≤ w := by rw [hw]; exact_mod_cast hw1
  have hN0 : N ≠ 0 := by linarith
  have e1 : S1 * N = m * w * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    exact this
  set μ : ℝ := m * w / N with hμ
  have hS1μ : S1 = μ * T := by rw [hμ]; field_simp; linarith
  have hsum : ∑ R ∈ P, (((R ∩ W).card : ℝ) - μ) ^ 2 = S2 - 2 * μ * S1 + T * μ ^ 2 := by
    have : ∀ R ∈ P, (((R ∩ W).card : ℝ) - μ) ^ 2 =
        ((R ∩ W).card : ℝ) ^ 2 - 2 * μ * ((R ∩ W).card : ℝ) + μ ^ 2 := fun R _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hP, Finset.card_powersetCard, nsmul_eq_mul]
  have hZle : (Z.card : ℝ) * μ ^ 2 ≤ ∑ R ∈ P, (((R ∩ W).card : ℝ) - μ) ^ 2 := by
    have hzs : ∑ R ∈ Z, (((R ∩ W).card : ℝ) - μ) ^ 2 = (Z.card : ℝ) * μ ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ => μ ^ 2), Finset.sum_const, nsmul_eq_mul]
      intro R hR
      rw [hZ, Finset.mem_filter] at hR
      rw [hR.2]; simp
    rw [← hzs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have hV : S2 / T - (S1 / T) ^ 2 = m * w * (N - w) * (N - m) / (N ^ 2 * (N - 1)) := hvar
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hμpos : 0 < μ := by rw [hμ]; positivity
  -- Z μ² ≤ T · Var
  have hkey : (Z.card : ℝ) * μ ^ 2 ≤ T * (m * w * (N - w) * (N - m) / (N ^ 2 * (N - 1))) := by
    rw [← hV]
    have : T * (S2 / T - (S1 / T) ^ 2) = S2 - 2 * μ * S1 + T * μ ^ 2 := by
      rw [hS1μ]; field_simp; ring
    rw [this, ← hsum]; exact hZle
  rw [div_le_div_iff₀ hTpos (by positivity)]
  rw [hμ] at hkey
  have hm0 : (0 : ℝ) < m := by linarith
  have hw0 : (0 : ℝ) < w := by linarith
  have h2 : (Z.card : ℝ) * (m * w / N) ^ 2 * (N ^ 2 * (N - 1)) ≤
      T * (m * w * (N - w) * (N - m)) := by
    have := mul_le_mul_of_nonneg_right hkey (le_of_lt (by positivity : (0 : ℝ) < N ^ 2 * (N - 1)))
    rw [mul_assoc T, div_mul_cancel₀ _ (by positivity)] at this
    exact this
  have h3 : (Z.card : ℝ) * (m * w) * (N - 1) * (m * w) ≤ T * ((N - w) * (N - m)) * (m * w) := by
    have e : (Z.card : ℝ) * (m * w / N) ^ 2 * (N ^ 2 * (N - 1)) =
        (Z.card : ℝ) * (m * w) * (N - 1) * (m * w) := by field_simp
    rw [e] at h2; linarith
  have := le_of_mul_le_mul_right h3 (by positivity)
  linarith
