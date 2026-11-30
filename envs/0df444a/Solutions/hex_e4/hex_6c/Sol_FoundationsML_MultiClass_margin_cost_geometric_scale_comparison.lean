-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_cost_geometric_scale_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:10.385059+00:00
-- url     : https://prove2.me/submissions/b600eda5-7b2c-43a3-b4f0-e5dc7d35ff20

import Mathlib

open Finset

theorem solution {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 1 < c) (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (φ : ℝ → ℝ) (hφ : Antitone φ) (hφ1 : ∀ x ≤ 0, φ x = 1) (f : Fin n → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ c⁻¹ ^ k < δ ∧ δ ≤ c * c⁻¹ ^ k ∧
      (1 / n : ℝ) * ∑ i, φ (f i / c⁻¹ ^ k) + 4 * (L * c ^ k) * R +
          Real.sqrt (Real.log k / n) ≤
        (1 / n : ℝ) * ∑ i, φ (f i / δ) + 4 * c * L / δ * R +
          Real.sqrt (Real.log (Real.logb c (c / δ)) / n) := by
  have hc0 : 0 < c := by linarith
  have hci : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hci0 : 0 < c⁻¹ := by positivity
  have hex : ∃ k : ℕ, 1 ≤ k ∧ c⁻¹ ^ k < δ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ0 hci
    exact ⟨k + 1, by omega, lt_of_le_of_lt (pow_le_pow_of_le_one hci0.le hci.le (by omega)) hk⟩
  classical
  set k := Nat.find hex with hkdef
  obtain ⟨hk1, hklt⟩ := Nat.find_spec hex
  have hklt' : c⁻¹ ^ k < δ := hklt
  have hkle : δ ≤ c * c⁻¹ ^ k := by
    by_cases h1 : k = 1
    · rw [h1, pow_one, mul_inv_cancel₀ hc0.ne']; exact hδ1
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have := hmin (by omega)
      calc δ ≤ c⁻¹ ^ (k - 1) := this
        _ = c * c⁻¹ ^ k := by
          rw [show k = (k - 1) + 1 from by omega, pow_succ]
          simp only [Nat.add_sub_cancel]
          field_simp
  refine ⟨k, hk1, hklt', hkle, ?_⟩
  have e : c ^ k * c⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
  have hck : 0 < c ^ k := pow_pos hc0 k
  have h2k : c ^ k * δ ≤ c := by
    have := mul_le_mul_of_nonneg_left hkle hck.le
    nlinarith
  have h2k' : 1 < c ^ k * δ := by
    have := mul_lt_mul_of_pos_left hklt' hck
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ∑ i, φ (f i / c⁻¹ ^ k) ≤ ∑ i, φ (f i / δ) := by
    refine sum_le_sum fun i _ => ?_
    rw [div_eq_mul_inv, inv_pow, inv_inv]
    rcases le_or_gt (f i) 0 with h | h
    · rw [hφ1 _ (mul_nonpos_of_nonpos_of_nonneg h hck.le),
        hφ1 _ (div_nonpos_of_nonpos_of_nonneg h hδ0.le)]
    · apply hφ
      rw [div_le_iff₀ hδ0]
      nlinarith
  have hb : 4 * (L * c ^ k) * R ≤ 4 * c * L / δ * R := by
    have : c ^ k ≤ c / δ := by rw [le_div_iff₀ hδ0]; exact h2k
    have : 4 * (L * c ^ k) ≤ 4 * c * L / δ := by
      have e2 : 4 * c * L / δ = 4 * (L * (c / δ)) := by ring
      rw [e2]; gcongr
    exact mul_le_mul_of_nonneg_right this hR
  have hcl : Real.sqrt (Real.log k / n) ≤ Real.sqrt (Real.log (Real.logb c (c / δ)) / n) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn'.le
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    apply Real.log_le_log hk0
    rw [Real.le_logb_iff_rpow_le hc (by positivity), Real.rpow_natCast, le_div_iff₀ hδ0]
    exact h2k
  have ha' : (1 / n : ℝ) * ∑ i, φ (f i / c⁻¹ ^ k) ≤ (1 / n : ℝ) * ∑ i, φ (f i / δ) :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  linarith
