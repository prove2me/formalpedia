-- Prove2me | solution 2 for NonPerronKyFan.sqrt5_irrational_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:36:56.240255+00:00
-- url     : https://prove2.me/submissions/5605bdd5-7e28-4144-8eb5-0f038ec504a1

import Mathlib
import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem nat5 : ∀ a b : Nat, a * a = 5 * (b * b) → a = 0 ∧ b = 0 := by
  have hp : Nat.Prime 5 := by norm_num
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    intro h
    have h5a : 5 ∣ a := by
      have : 5 ∣ a * a := ⟨b * b, h⟩
      rcases (Nat.Prime.dvd_mul hp).mp this with h | h <;> exact h
    obtain ⟨c, rfl⟩ := h5a
    have h2 : b * b = 5 * (c * c) := by nlinarith
    by_cases hb : b = 0
    · subst hb; simp at h2; subst h2; simp
    · have hlt : c < b := by
        by_contra hge
        push Not at hge
        have : b * b ≤ c * c := Nat.mul_le_mul hge hge
        have hc : 0 < c := by
          rcases Nat.eq_zero_or_pos c with hc | hc
          · subst hc; simp at h2; exact absurd h2 hb
          · exact hc
        nlinarith
      have := ih c hlt b h2
      omega
theorem solution (a b : Int) (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by
  have := nat5 a.natAbs b.natAbs (by
    have h' := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using h')
  omega
