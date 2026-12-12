-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:59:24.194792+00:00
-- url     : https://prove2.me/submissions/99330fce-90a7-46e4-b6a2-4e02b7aadf2b

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
import Theorems.hex_14.hex_21.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_prime_dvd_mul
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p m : Nat} (hp : IsPrime p) :
    mobius (p * (p * m)) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp [mobius]
  · induction m using strongInd generalizing p with
    | _ m ih =>
      have hppm2 : 2 ≤ p * (p * m) := by
        have := hp.1
        have h1 : 1 ≤ m := by omega
        have h2 : p ≤ p * m := by simpa using Nat.mul_le_mul_left p h1
        have h3 : 1 ≤ p * m := by omega
        have h4 : p ≤ p * (p * m) := by simpa using Nat.mul_le_mul_left p h3
        omega
      cases heq : p * (p * m) with
      | zero => omega
      | succ r =>
        cases r with
        | zero => omega
        | succ s =>
          have hspec := minPrimeFactor_spec (s + 2) (by omega)
          let q := minPrimeFactor (s + 2)
          have hq_unfold : mobius (s + 2) =
              if q ∣ ((s + 2) / q) then 0 else -(mobius ((s + 2) / q)) := by
            conv => lhs; unfold mobius
            simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
            rfl
          rw [hq_unfold]
          by_cases hqp : q = p
          · have hdiv : (s + 2) / q = q * m := by
              rw [hqp, ← heq]; exact Nat.mul_div_right (p * m) (by have := hp.1; omega)
            rw [hdiv]
            simp only [Nat.dvd_mul_right q m, ↓reduceIte]
          · have hqm : q ∣ m := by
              have hq1 : q ∣ p * (p * m) := heq ▸ hspec.2.1
              rcases prime_dvd_mul hspec.1 hq1 with h1 | h2
              · rcases hp.2 q h1 with h1' | h2'
                · have := hspec.1.1; omega
                · exact absurd h2' hqp
              · rcases prime_dvd_mul hspec.1 h2 with h1' | h2'
                · rcases hp.2 q h1' with h1'' | h2''
                  · have := hspec.1.1; omega
                  · exact absurd h2'' hqp
                · exact h2'
            rcases hqm with ⟨m', rfl⟩
            have hm'0 : m' ≠ 0 := by intro h0; subst h0; simp at hm
            have hdiv : (s + 2) / q = p * (p * m') := by
              have : s + 2 = q * (p * (p * m')) := by
                rw [← heq]; ac_rfl
              rw [this]
              exact Nat.mul_div_right _ (by have := hspec.1.1; omega)
            rw [hdiv]
            split
            · rfl
            · have hlt : m' < q * m' := by
                have := hspec.1.1
                have := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (Nat.pos_of_ne_zero hm'0)
                simpa using this
              rw [ih m' hlt hp hm'0]
              rfl
