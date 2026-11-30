-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_3_tape_layout
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:07.4771+00:00
-- url     : https://prove2.me/submissions/122f4f9f-706a-453a-ab6a-0f0eb43b7232

import Mathlib

theorem solution (s : ℕ) (p : ℕ) (hp : 1 ≤ p) :
    ∃! ji : ℕ × ℕ, 1 ≤ ji.1 ∧ ji.2 ≤ s ∧ p = (ji.1 - 1) * (s + 1) + 1 + ji.2 := by
  have hlt : (p - 1) % (s + 1) < s + 1 := Nat.mod_lt (p - 1) (Nat.succ_pos s)
  have hdm : (s + 1) * ((p - 1) / (s + 1)) + (p - 1) % (s + 1) = p - 1 := Nat.div_add_mod (p - 1) (s + 1)
  refine ⟨((p - 1) / (s + 1) + 1, (p - 1) % (s + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Nat.le_add_left 1 _
  · show (p - 1) % (s + 1) ≤ s
    generalize (p - 1) % (s + 1) = r at hlt; omega
  · show p = ((p - 1) / (s + 1) + 1 - 1) * (s + 1) + 1 + (p - 1) % (s + 1)
    rw [Nat.add_sub_cancel, mul_comm]
    generalize (p - 1) / (s + 1) = q at hdm ⊢
    generalize (p - 1) % (s + 1) = r at hdm ⊢
    omega
  · rintro ⟨j, i⟩ ⟨hj, hi, hpji⟩
    dsimp only at hj hi hpji
    have hp1 : p - 1 = i + (s + 1) * (j - 1) := by
      rw [hpji]; generalize j - 1 = m; rw [mul_comm]; omega
    have hdiv : (p - 1) / (s + 1) = j - 1 := by
      rw [hp1, Nat.add_mul_div_left _ _ (Nat.succ_pos s), Nat.div_eq_of_lt (Nat.lt_succ_of_le hi)]
      simp
    have hmod : (p - 1) % (s + 1) = i := by
      rw [hp1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
    rw [hdiv, hmod, Nat.sub_add_cancel hj]
