-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.spinBit_inj_mod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:35:11.340572+00:00
-- url     : https://prove2.me/submissions/e607586b-67b8-40c0-8cf0-dee241ba0a68

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (L a b : Nat) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : ∀ m, m < L → spinBit a m = spinBit b m) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < L
  · have := h m hm
    unfold spinBit at this
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h1 : a / 2 ^ m % 2 = 0 <;> by_cases h2 : b / 2 ^ m % 2 = 0 <;> simp [h1, h2] at this ⊢ <;> omega
  · have h1 : a < 2 ^ m := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b < 2 ^ m := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
