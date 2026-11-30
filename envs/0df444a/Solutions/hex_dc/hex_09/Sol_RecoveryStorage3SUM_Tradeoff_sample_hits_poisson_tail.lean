-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_poisson_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:21:49.348162+00:00
-- url     : https://prove2.me/submissions/dadc548b-da74-4457-8007-233104dcb376

import Theorems.hex_d7.hex_b8.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_upper_tail
import Theorems.hex_fe.hex_55.Thm_RecoveryStorage3SUM_Tradeoff_avoid_prob

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m k : ℕ)
    (hm : m ≤ U.card) (hN : 0 < U.card) :
    (((U.powersetCard m).filter (fun R => k ≤ (R ∩ W).card)).card : ℝ) /
        (U.card.choose m : ℝ) ≤
      ((m : ℝ) * W.card / U.card) ^ k / (k.factorial : ℝ) := by
  set Tk := ((U.powersetCard m).filter (fun R => k ≤ (R ∩ W).card)).card with hTk
  have hCm : (0 : ℝ) < U.card.choose m := by exact_mod_cast Nat.choose_pos hm
  have hNr : (0 : ℝ) < U.card := by exact_mod_cast hN
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rcases lt_or_ge U.card k with hkN | hkN
  · -- no `m`-subset can contain `k > N ≥ m` elements of `W`
    have : Tk = 0 := by
      rw [hTk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro R hR hk
      have h1 : (R ∩ W).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
      rw [(Finset.mem_powersetCard.mp hR).2] at h1
      omega
    rw [this]; simp only [Nat.cast_zero, zero_div]; positivity
  have hCk : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hkN
  have htail := sample_hits_upper_tail U W hW m k
  have htail' : (Tk : ℝ) * U.card.choose k ≤
      (m.choose k : ℝ) * W.card.choose k * U.card.choose m := by
    exact_mod_cast htail
  have hav := avoid_prob U.card W.card (Finset.card_le_card hW) k
  have hav' : (W.card.choose k : ℝ) * (U.card : ℝ) ^ k ≤ (W.card : ℝ) ^ k * U.card.choose k := by
    exact_mod_cast hav
  have hmk : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hwk : (W.card.choose k : ℝ) / U.card.choose k ≤ ((W.card : ℝ) / U.card) ^ k := by
    rw [div_pow, div_le_div_iff₀ hCk (by positivity)]; linarith
  rw [div_le_iff₀ hCm]
  have step1 : (Tk : ℝ) ≤ (m.choose k : ℝ) * ((W.card.choose k : ℝ) / U.card.choose k) *
      U.card.choose m := by
    have : (m.choose k : ℝ) * ((W.card.choose k : ℝ) / U.card.choose k) * U.card.choose m =
        (m.choose k : ℝ) * W.card.choose k * U.card.choose m / U.card.choose k := by
      field_simp
    rw [this, le_div_iff₀ hCk]; exact htail'
  calc (Tk : ℝ) ≤ (m.choose k : ℝ) * ((W.card.choose k : ℝ) / U.card.choose k) *
        U.card.choose m := step1
    _ ≤ ((m : ℝ) ^ k / k.factorial) * (((W.card : ℝ) / U.card) ^ k) * U.card.choose m := by
        apply mul_le_mul_of_nonneg_right _ hCm.le
        exact mul_le_mul hmk hwk (by positivity) (by positivity)
    _ = ((m : ℝ) * W.card / U.card) ^ k / (k.factorial : ℝ) * (U.card.choose m : ℝ) := by
        simp only [div_pow, mul_pow]; ring
