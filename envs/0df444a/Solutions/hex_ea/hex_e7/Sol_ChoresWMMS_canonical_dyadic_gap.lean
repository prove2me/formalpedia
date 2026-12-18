-- Prove2me | solution 1 for ChoresWMMS.canonical_dyadic_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:02.714677+00:00
-- url     : https://prove2.me/submissions/d46ffd95-e6ff-4843-b897-756373ce919b

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS
namespace DG

lemma pow_cmp (ω : ℝ) (hω : 0 < ω) (p q : ℕ) (h : ω / 2 ^ q < ω / 2 ^ p) :
    p < q := by
  by_contra hc
  rw [not_lt] at hc
  have h2 : (2:ℝ) ^ q ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hc
  have : ω / 2 ^ p ≤ ω / 2 ^ q := div_le_div_of_nonneg_left hω.le (by positivity) h2
  linarith

end DG
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DG in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (i a : Fin n) (e : Fin m) :
    (I.w a < I.v i e → 2 * I.w a ≤ I.v i e) ∧
    (I.v i e ≤ I.w a → ∃ d : ℕ, I.w a = 2 ^ d * I.v i e) := by
  obtain ⟨⟨hw, -⟩, -, -, hwd, -, hvd, -, -⟩ := hI
  have hω : 0 < I.w 0 := hw 0
  obtain ⟨q, hq⟩ := hwd a
  obtain ⟨p, hp⟩ := hvd i e
  have hsplit : ∀ x y : ℕ, x ≤ y → (2:ℝ) ^ y = 2 ^ x * 2 ^ (y - x) := fun x y h => by
    rw [← pow_add, Nat.add_sub_cancel' h]
  constructor
  · intro h
    rw [hq, hp] at h ⊢
    have hpq := pow_cmp _ hω p q h
    rw [hsplit p q hpq.le]
    have h1 : (2:ℝ) ≤ 2 ^ (q - p) := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q - p) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 < I.w 0 / 2 ^ p := by positivity
    rw [← div_div]
    have : I.w 0 / 2 ^ p / 2 ^ (q - p) ≤ I.w 0 / 2 ^ p / 2 :=
      div_le_div_of_nonneg_left hpos.le (by norm_num) h1
    linarith
  · intro h
    rw [hq, hp] at h ⊢
    have hqp : q ≤ p := by
      rcases h.lt_or_eq with h' | h'
      · exact (pow_cmp _ hω q p h').le
      · by_contra hc
        rw [not_le] at hc
        have := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hc
        have : I.w 0 / 2 ^ q < I.w 0 / 2 ^ p := div_lt_div_of_pos_left hω (by positivity) this
        linarith
    refine ⟨p - q, ?_⟩
    rw [hsplit q p hqp]
    field_simp
