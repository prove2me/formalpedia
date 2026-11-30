-- Prove2me | solution 1 for FoundationsRL.LSVI.final_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:24.063047+00:00
-- url     : https://prove2.me/submissions/418a150b-a8a9-4eb8-9b9c-abdf4c636ab4

import Mathlib

open MeasureTheory ProbabilityTheory

lemma EA_core (d H T L ℓ c lδ : ℝ) (hdR : 1 ≤ d) (hHR : 1 ≤ H) (hTR : 1 ≤ T)
    (hlog2 : 0.6931471803 < Real.log 2) (hL2 : Real.log 2 ≤ L) (hLδ : lδ ≤ L)
    (hd3ℓ : (1 : ℝ) / 2 ≤ d ^ 3 * ℓ) (hℓ0 : 0 ≤ ℓ) (hc : 0 ≤ c) :
    H * ((1 + 2 * Real.sqrt (c * d ^ 2 * L)) * Real.sqrt (2 * d * T * ℓ)) +
      Real.sqrt (2 * T * H * lδ) ≤ (4 + 4 * Real.sqrt c) * H * Real.sqrt (d ^ 3 * T * L * ℓ) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨X, hXdef⟩ : ∃ X, X = Real.sqrt (d ^ 3 * T * L * ℓ) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = Real.sqrt (2 * d * T * ℓ) := ⟨_, rfl⟩
  rw [← hXdef, ← hPdef]
  have hX0 : 0 ≤ X := hXdef ▸ Real.sqrt_nonneg _
  have hX2 : X ^ 2 = d ^ 3 * T * L * ℓ := by rw [hXdef]; exact Real.sq_sqrt (by positivity)
  have hP0 : 0 ≤ P := hPdef ▸ Real.sqrt_nonneg _
  have hP2 : P ^ 2 = 2 * d * T * ℓ := by rw [hPdef]; exact Real.sq_sqrt (by positivity)
  have hl0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hl2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _

  have hkey : d * Real.sqrt L * P = Real.sqrt 2 * X := by
    have h1 : 0 ≤ d * Real.sqrt L * P := by positivity
    have h2 : 0 ≤ Real.sqrt 2 * X := by positivity
    have : (d * Real.sqrt L * P) ^ 2 = (Real.sqrt 2 * X) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hl2, hP2, hX2, hr2]; ring
    nlinarith [sq_nonneg (d * Real.sqrt L * P - Real.sqrt 2 * X),
      sq_nonneg (d * Real.sqrt L * P + Real.sqrt 2 * X)]

  have hsq : Real.sqrt (c * d ^ 2 * L) = Real.sqrt c * d * Real.sqrt L := by
    rw [Real.sqrt_mul (show 0 ≤ c * d ^ 2 by positivity) L, Real.sqrt_mul hc (d ^ 2),
      Real.sqrt_sq (show (0 : ℝ) ≤ d by positivity)]

  have hlg0 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (by linarith)
  have hlgL : Real.sqrt (Real.log 2) ≤ d * Real.sqrt L := by
    calc Real.sqrt (Real.log 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL2
      _ ≤ d * Real.sqrt L := by nlinarith
  have hlg2 : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt (by linarith)
  have hconst : Real.sqrt 2 ≤ (171/100 : ℝ) * Real.sqrt (Real.log 2) := by
    have h : (Real.sqrt 2) ^ 2 ≤ ((171/100 : ℝ) * Real.sqrt (Real.log 2)) ^ 2 := by
      rw [mul_pow, hlg2, hr2]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ hr0 (by positivity) two_ne_zero).1 h
  have hP : P ≤ (171/100 : ℝ) * X := by
    have h1 : Real.sqrt (Real.log 2) * P ≤ Real.sqrt 2 * X := by
      rw [← hkey]; exact mul_le_mul_of_nonneg_right hlgL hP0
    have h2 : Real.sqrt 2 * X ≤ (171/100 : ℝ) * Real.sqrt (Real.log 2) * X :=
      mul_le_mul_of_nonneg_right hconst hX0
    have h3 : Real.sqrt (Real.log 2) * P ≤ Real.sqrt (Real.log 2) * ((171/100 : ℝ) * X) := by
      have e : (171/100 : ℝ) * Real.sqrt (Real.log 2) * X =
          Real.sqrt (Real.log 2) * ((171/100 : ℝ) * X) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hlg0
  have hfirst : (1 + 2 * Real.sqrt (c * d ^ 2 * L)) * P ≤
      ((171/100 : ℝ) + 2 * Real.sqrt 2 * Real.sqrt c) * X := by
    rw [hsq]
    have : Real.sqrt c * d * Real.sqrt L * P = Real.sqrt c * (Real.sqrt 2 * X) := by
      rw [← hkey]; ring
    calc (1 + 2 * (Real.sqrt c * d * Real.sqrt L)) * P
        = P + 2 * (Real.sqrt c * d * Real.sqrt L * P) := by ring
      _ = P + 2 * (Real.sqrt c * (Real.sqrt 2 * X)) := by rw [this]
      _ ≤ _ := by linarith
  have hsecond : Real.sqrt (2 * T * H * lδ) ≤ 2 * H * X := by
    have h1 : 2 * T * H * lδ ≤ (2 * H * X) ^ 2 := by
      have e : (2 * H * X) ^ 2 = 4 * H ^ 2 * T * L * (d ^ 3 * ℓ) := by
        rw [mul_pow, mul_pow, hX2]; ring
      rw [e]
      have : 2 * T * H * lδ ≤ 2 * T * H * L :=
        mul_le_mul_of_nonneg_left hLδ (by positivity)
      have : 2 * T * H * L ≤ 4 * H ^ 2 * T * L * (d ^ 3 * ℓ) := by
        have hA : 0 ≤ 2 * T * L := by positivity
        have hHH : H ≤ H ^ 2 := by nlinarith
        have h1 : H * (2 * T * L) ≤ H ^ 2 * (2 * T * L) := mul_le_mul_of_nonneg_right hHH hA
        have h2 := mul_le_mul_of_nonneg_left hd3ℓ (show 0 ≤ 4 * H ^ 2 * T * L by positivity)
        nlinarith
      linarith
    calc Real.sqrt (2 * T * H * lδ) ≤ Real.sqrt ((2 * H * X) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = 2 * H * X := Real.sqrt_sq (by positivity)
  have hr2le : Real.sqrt 2 ≤ 2 :=
    (pow_le_pow_iff_left₀ hr0 (by norm_num) two_ne_zero).1 (by rw [hr2]; norm_num)
  calc H * ((1 + 2 * Real.sqrt (c * d ^ 2 * L)) * P) +
        Real.sqrt (2 * T * H * lδ)
      ≤ H * (((171/100 : ℝ) + 2 * Real.sqrt 2 * Real.sqrt c) * X) + 2 * H * X := by
        have := mul_le_mul_of_nonneg_left hfirst (show (0 : ℝ) ≤ H by positivity)
        linarith
    _ ≤ (4 + 4 * Real.sqrt c) * H * X := by
        have hA : 0 ≤ H * X := by positivity
        have h1 : Real.sqrt 2 * Real.sqrt c ≤ 2 * Real.sqrt c :=
          mul_le_mul_of_nonneg_right hr2le hs0
        have h2 := mul_le_mul_of_nonneg_right h1 hA
        have h3 : 0 ≤ Real.sqrt c * (H * X) := by positivity
        linarith

theorem solution (d H T : ℕ) (hd : 1 ≤ d) (hHT : 2 ≤ H * T) (δ c : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hc : 0 ≤ c) :
    (H : ℝ) * ((1 + 2 * Real.sqrt (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))) *
        Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d))) +
      Real.sqrt (2 * T * H * Real.log (2 / δ)) ≤
    (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T * Real.log ((H : ℝ) * T / δ) *
      Real.log (1 + (T : ℝ) / d)) := by
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hHTR : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 ≤ Real.log ((H : ℝ) * T / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; nlinarith
  have hLδ : Real.log (2 / δ) ≤ Real.log ((H : ℝ) * T / δ) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right hHTR hδ.le

  have hℓlow : (T : ℝ) / (d + T) ≤ Real.log (1 + (T : ℝ) / d) := by
    have hpos : 0 < 1 + (T : ℝ) / d := by positivity
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + (T : ℝ) / d)⁻¹ = (T : ℝ) / (d + T) := by
      field_simp; ring
    rw [e] at this; exact this
  have hℓ0 : 0 ≤ Real.log (1 + (T : ℝ) / d) := le_trans (by positivity) hℓlow
  have hd3ℓ : (1 : ℝ) / 2 ≤ (d : ℝ) ^ 3 * Real.log (1 + (T : ℝ) / d) := by
    have h1 : (1 : ℝ) / 2 ≤ (d : ℝ) ^ 3 * ((T : ℝ) / (d + T)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (d : ℝ) ≤ (d : ℝ) ^ 3 * T := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ 2 * T := by nlinarith
        nlinarith
      have : (T : ℝ) ≤ (d : ℝ) ^ 3 * T := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hdR
        nlinarith
      nlinarith
    calc (1 : ℝ) / 2 ≤ _ := h1
      _ ≤ (d : ℝ) ^ 3 * Real.log (1 + (T : ℝ) / d) := mul_le_mul_of_nonneg_left hℓlow (by positivity)
  exact EA_core d H T _ _ c _ hdR hHR hTR hlog2 hL2 hLδ hd3ℓ hℓ0 hc
