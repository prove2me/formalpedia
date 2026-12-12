-- Prove2me | solution 1 for WalshScramble.sumInt_xor_perm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:36:37.58616+00:00
-- url     : https://prove2.me/submissions/49744cc7-e311-4805-a55c-5aedefa15127

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_aa.hex_64.Thm_WalshScramble_sumInt_congr
import Theorems.hex_15.hex_c3.Thm_WalshScramble_testBit_add_pow2_lt
import Theorems.hex_55.hex_71.Thm_WalshScramble_testBit_add_pow2_self

open WalshScramble

theorem solution (k τ : Nat) (hτ : τ < 2 ^ k) (f : Nat → Int) :
    sumInt (2 ^ k) (fun α => f (α ^^^ τ)) = sumInt (2 ^ k) f := by
  induction k generalizing τ f with
  | zero =>
    have hτ0 : τ = 0 := by omega
    subst hτ0
    simp [sumInt]
  | succ m ih =>
    have hsplit : ∀ (g : Nat → Int),
        sumInt (2 ^ (m + 1)) g =
        sumInt (2 ^ m) g + sumInt (2 ^ m) (fun α => g (2 ^ m + α)) := by
      intro g
      have hgen : ∀ t : Nat, sumInt (2 ^ m + t) g = sumInt (2 ^ m) g + sumInt t (fun α => g (2 ^ m + α)) := by
        intro t
        induction t with
        | zero => simp [sumInt]
        | succ r ihr =>
          have h1 : 2 ^ m + (r + 1) = (2 ^ m + r) + 1 := by omega
          rw [h1]
          simp only [sumInt, ihr]
          omega
      have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      rw [hp, hgen (2 ^ m)]
    rw [hsplit (fun α => f (α ^^^ τ)), hsplit f]
    have hxor_high : ∀ a b : Nat, a < 2 ^ m → b < 2 ^ m →
        (2 ^ m + a) ^^^ b = 2 ^ m + (a ^^^ b) := by
      intro a b ha hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      by_cases hi : i < m
      · have h1 : Nat.testBit (2 ^ m + a) i = Nat.testBit a i := by
          rw [Nat.add_comm]; exact testBit_add_pow2_lt a m i hi
        have h2 : Nat.testBit (2 ^ m + (a ^^^ b)) i = Nat.testBit (a ^^^ b) i := by
          rw [Nat.add_comm]; exact testBit_add_pow2_lt (a ^^^ b) m i hi
        rw [h1, h2, Nat.testBit_xor]
      · by_cases him : i = m
        · rw [him, testBit_add_pow2_self a m ha, Nat.testBit_lt_two_pow hb,
              testBit_add_pow2_self (a ^^^ b) m (Nat.xor_lt_two_pow ha hb)]
          rfl
        · have hp2 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt1 : 2 ^ m + a < 2 ^ i := by
            have : 2 ^ m + a < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.lt_of_lt_of_le this hp2
          have hlt2 : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
          have hltab : a ^^^ b < 2 ^ m := Nat.xor_lt_two_pow ha hb
          have hlt3 : 2 ^ m + (a ^^^ b) < 2 ^ i := by
            have : 2 ^ m + (a ^^^ b) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.lt_of_lt_of_le this hp2
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt3]
          rfl
    have hxor_both : ∀ a b : Nat, a < 2 ^ m → b < 2 ^ m →
        (2 ^ m + a) ^^^ (2 ^ m + b) = a ^^^ b := by
      intro a b ha hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_xor]
      by_cases hi : i < m
      · have h1 : Nat.testBit (2 ^ m + a) i = Nat.testBit a i := by
          rw [Nat.add_comm]; exact testBit_add_pow2_lt a m i hi
        have h2 : Nat.testBit (2 ^ m + b) i = Nat.testBit b i := by
          rw [Nat.add_comm]; exact testBit_add_pow2_lt b m i hi
        rw [h1, h2]
      · by_cases him : i = m
        · rw [him, testBit_add_pow2_self a m ha, testBit_add_pow2_self b m hb,
              Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
          rfl
        · have hp2 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt1 : 2 ^ m + a < 2 ^ i := by
            have : 2 ^ m + a < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.lt_of_lt_of_le this hp2
          have hlt2 : 2 ^ m + b < 2 ^ i := by
            have : 2 ^ m + b < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.lt_of_lt_of_le this hp2
          have hlta : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
          have hltb : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2,
              Nat.testBit_lt_two_pow hlta, Nat.testBit_lt_two_pow hltb]
    by_cases hlow : τ < 2 ^ m
    · have hA := ih τ hlow f
      have hB : sumInt (2 ^ m) (fun α => f ((2 ^ m + α) ^^^ τ)) =
                sumInt (2 ^ m) (fun α => f (2 ^ m + α)) := by
        calc sumInt (2 ^ m) (fun α => f ((2 ^ m + α) ^^^ τ))
            = sumInt (2 ^ m) (fun α => f (2 ^ m + (α ^^^ τ))) :=
              sumInt_congr (2 ^ m) _ _ (fun α hα => by rw [hxor_high α τ hα hlow])
          _ = sumInt (2 ^ m) (fun α => f (2 ^ m + α)) :=
              ih τ hlow (fun α => f (2 ^ m + α))
      rw [hA, hB]
    · let τ' := τ - 2 ^ m
      have hτ' : τ' < 2 ^ m := by rw [Nat.pow_succ] at hτ; omega
      have hτeq : τ = 2 ^ m + τ' := by omega
      have hA : sumInt (2 ^ m) (fun α => f (α ^^^ τ)) =
                sumInt (2 ^ m) (fun α => f (2 ^ m + α)) := by
        calc sumInt (2 ^ m) (fun α => f (α ^^^ τ))
            = sumInt (2 ^ m) (fun α => f (2 ^ m + (α ^^^ τ'))) :=
              sumInt_congr (2 ^ m) _ _ (fun α hα => by
                rw [hτeq, Nat.xor_comm α, hxor_high τ' α hτ' hα, Nat.xor_comm])
          _ = sumInt (2 ^ m) (fun α => f (2 ^ m + α)) :=
              ih τ' hτ' (fun α => f (2 ^ m + α))
      have hB : sumInt (2 ^ m) (fun α => f ((2 ^ m + α) ^^^ τ)) = sumInt (2 ^ m) f := by
        calc sumInt (2 ^ m) (fun α => f ((2 ^ m + α) ^^^ τ))
            = sumInt (2 ^ m) (fun α => f (α ^^^ τ')) :=
              sumInt_congr (2 ^ m) _ _ (fun α hα => by
                rw [hτeq, hxor_both α τ' hα hτ'])
          _ = sumInt (2 ^ m) f := ih τ' hτ' f
      rw [hA, hB, Int.add_comm]
