-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.popcount_shift_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:34:35.347372+00:00
-- url     : https://prove2.me/submissions/2dc10b82-301e-43be-9328-80e8579194fe

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem bit_shift (k L j : Nat) (hj : j < L) : ((k + 2 ^ L) / 2 ^ j) % 2 = (k / 2 ^ j) % 2 := by
  have h : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    have : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have h2 : 2 ∣ 2 ^ (L - j) := Nat.dvd_of_pow_dvd (by omega) (Nat.dvd_refl _)
  rw [h]; omega

theorem pc_shift (S L m : Nat) (hm : m ≤ L) : popcount (S + 2 ^ L) m = popcount S m := by
  induction m with
  | zero => simp [popcount]
  | succ n ih =>
    have := ih (by omega)
    have hb := bit_shift S L n (by omega)
    simp only [popcount]
    rw [this, hb]

theorem solution (S L : Nat) (hS : S < 2 ^ L) :
    popcount (S + 2 ^ L) (L + 1) = popcount S L + 1 ∧ popcount S (L + 1) = popcount S L := by
  have hq : (S + 2 ^ L) / 2 ^ L = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hS]
  have hq0 : S / 2 ^ L = 0 := Nat.div_eq_of_lt hS
  constructor
  · simp only [popcount]
    rw [pc_shift S L L (Nat.le_refl _), hq]
    simp
  · simp only [popcount]
    rw [hq0]
    simp
