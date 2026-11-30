-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.end_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T22:42:58.537032+00:00
-- url     : https://prove2.me/submissions/2582c522-8d95-4416-9fef-3306b9379603

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic


set_option autoImplicit false

theorem solution (d : ℕ) (hd : d % 4 = 3) (l : ℕ) [Fact l.Prime]
    (hin : ¬ ∃ a : ZMod l, a ^ 2 = -(d : ZMod l)) : ¬ l ∣ (d + 1) / 4 := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hm : (d + 1) % 4 = 0 := by
    rw [Nat.add_mod, hd] <;> decide
  have he := Nat.mod_add_div (d + 1) 4
  rw [hm, hk] at he
  have hz : (d : ZMod l) + 1 = 0 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod l)) he.symm
  apply hin
  refine ⟨1, ?_⟩
  calc
    (1 : ZMod l) ^ 2 = -(d : ZMod l) + ((d : ZMod l) + 1) := by ring
    _ = -(d : ZMod l) := by rw [hz, add_zero]
