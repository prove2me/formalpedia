-- Prove2me | solution 1 for PvsNP.binary_countdown_ticks_near_budget
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:02:14.927229+00:00
-- url     : https://prove2.me/submissions/159092dd-feb7-45ba-9ec5-7d4706853275

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution (carryCount : ℕ → ℕ → ℕ)
    (zero : ∀ value, carryCount 0 value = 0)
    (step : ∀ depth value, carryCount (depth + 1) value =
      value / 2 + carryCount depth (value / 2))
    (depth budget : ℕ) (fits : budget / 3 < 2 ^ depth) :
    let steps := budget / 3 + 2 * carryCount depth (budget / 3)
    steps ≤ budget ∧ budget - steps ≤ 2 * depth + 2 := by
  have close (bits value : ℕ) (within : value < 2 ^ bits) :
      carryCount bits value ≤ value ∧ value ≤ carryCount bits value + bits := by
    induction bits generalizing value with
    | zero =>
      have empty : value = 0 := by simpa using within
      simp [empty, zero]
    | succ bits ih =>
      rw [Nat.pow_succ] at within
      have smaller : value / 2 < 2 ^ bits := by omega
      obtain ⟨lower, upper⟩ := ih (value / 2) smaller
      rw [step]
      omega
  obtain ⟨lower, upper⟩ := close depth (budget / 3) fits
  dsimp
  omega
