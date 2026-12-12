-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.spinBit_inj_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:32:43.987378+00:00
-- url     : https://prove2.me/submissions/cca3baef-6f9c-4cc8-b59f-2f4d5d0ec8cb

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (L a b : Nat) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : ∀ m, m < L → spinBit a m = spinBit b m) : a = b := by
  induction L generalizing a b with
  | zero => simp at ha hb; omega
  | succ L ih =>
    have hlow : ∀ m, m < L → spinBit (a % 2 ^ L) m = spinBit (b % 2 ^ L) m := by
      intro m hm
      have hmod_bit : ∀ x, spinBit (x % 2 ^ L) m = spinBit x m := by
        intro x
        unfold spinBit
        have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (L - m) := by
          have : L - m = (L - m - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have hx : x = x % 2 ^ L + (x / 2 ^ L) * 2 ^ L := by
          have := Nat.div_add_mod x (2 ^ L); rw [Nat.mul_comm] at this; omega
        rcases heven with ⟨t, ht⟩
        have hq : x / 2 ^ m = (x % 2 ^ L) / 2 ^ m + (x / 2 ^ L) * (2 * t) := by
          have hmul_eq : x = x % 2 ^ L + ((x / 2 ^ L) * (2 * t)) * 2 ^ m := by
            have h1 : (x / 2 ^ L) * (2 ^ m * (2 * t)) = ((x / 2 ^ L) * (2 * t)) * 2 ^ m := by
              rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ m)]
            rw [← h1, ← ht, ← hdiv]; exact hx
          exact (congrArg (· / 2 ^ m) hmul_eq).trans (Nat.add_mul_div_right _ _ hpos)
        rw [hq]
        have hparity : ((x % 2 ^ L) / 2 ^ m + x / 2 ^ L * (2 * t)) % 2 = ((x % 2 ^ L) / 2 ^ m) % 2 := by
          have h2 : x / 2 ^ L * (2 * t) = 2 * (x / 2 ^ L * t) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (x / 2 ^ L) 2, Nat.mul_assoc]
          rw [h2]; omega
        rw [hparity]
      rw [hmod_bit a, hmod_bit b]; exact h m (by omega)
    have hmod_eq : a % 2 ^ L = b % 2 ^ L :=
      ih (a % 2 ^ L) (b % 2 ^ L) (Nat.mod_lt a (Nat.pow_pos (by omega))) (Nat.mod_lt b (Nat.pow_pos (by omega))) hlow
    have htop := h L (by omega)
    unfold spinBit at htop
    have haq : a / 2 ^ L < 2 := by
      have : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      exact Nat.div_lt_of_lt_mul (by omega)
    have hbq : b / 2 ^ L < 2 := by
      have : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      exact Nat.div_lt_of_lt_mul (by omega)
    have ha01 : a / 2 ^ L = 0 ∨ a / 2 ^ L = 1 := by
      generalize a / 2 ^ L = q at haq; omega
    have hb01 : b / 2 ^ L = 0 ∨ b / 2 ^ L = 1 := by
      generalize b / 2 ^ L = q at hbq; omega
    have hdiv_eq : a / 2 ^ L = b / 2 ^ L := by
      rcases ha01 with h1 | h1 <;> rcases hb01 with h2 | h2 <;> simp [h1, h2] at htop ⊢
    rw [← Nat.div_add_mod a (2 ^ L), ← Nat.div_add_mod b (2 ^ L), hdiv_eq, hmod_eq]
