-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.popcount_shift_top
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:36:56.274479+00:00
-- url     : https://prove2.me/submissions/a3d369d0-4b7b-492b-8b6e-64f79267bde0

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (S L : Nat) (hS : S < 2 ^ L) :
    popcount (S + 2 ^ L) (L + 1) = popcount S L + 1 ∧ popcount S (L + 1) = popcount S L := by
  have hlow : ∀ m, m ≤ L → popcount (S + 2 ^ L) m = popcount S m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [popcount, ih (by omega)]
      have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ∣ 2 ^ (L - m) := by
        have : L - m = (L - m - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      have hq : (S + 2 ^ L) / 2 ^ m = S / 2 ^ m + 2 ^ (L - m) := by
        rw [hdiv, Nat.mul_comm (2 ^ m), Nat.add_mul_div_right _ _ hpos]
      rw [hq]
      rcases heven with ⟨t, ht⟩
      rw [ht]
      have hmod : (S / 2 ^ m + 2 * t) % 2 = (S / 2 ^ m) % 2 := by omega
      rw [hmod]
  have hposL : 0 < 2 ^ L := Nat.pow_pos (by omega)
  have hq0 : S / 2 ^ L = 0 := Nat.div_eq_of_lt hS
  have hq1 : (S + 2 ^ L) / 2 ^ L = 1 := by
    have : S + 2 ^ L = S + 1 * 2 ^ L := by omega
    rw [this, Nat.add_mul_div_right _ _ hposL, hq0]
  constructor
  · simp only [popcount, hlow L (Nat.le_refl L), hq1]; rfl
  · simp only [popcount, hq0]; rfl
