-- Prove2me | solution 1 for PvsNP.center_walk_samples_each_active_block
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:06.475605+00:00
-- url     : https://prove2.me/submissions/8faf8765-b0fd-4efd-bc51-daa4608937eb

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic

set_option autoImplicit false

theorem solution (active : ℕ → Bool) (center : ℕ → ℕ)
    (gap : ∀ i, active i = true → active (i + 1) = false)
    (initial : active (center 0) = false)
    (step : ∀ j, center (j + 1) =
      center j + 1 + (active (center j + 1)).toNat)
    (hops address : ℕ) (first : center 0 ≤ address) (last : address < center hops) :
    active address = true ↔
      ∃! j, j < hops ∧ address = center j + 1 ∧ center (j + 1) = center j + 2 := by
  have inactive (j : ℕ) : active (center j) = false := by
    cases j with
    | zero => exact initial
    | succ j =>
        rw [step]
        cases flag : active (center j + 1)
        · simpa using flag
        · change active (center j + 1 + 1) = false
          exact gap (center j + 1) flag
  have increasing : StrictMono center := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [step]
    omega
  constructor
  · intro observed
    have covered (stop : ℕ) (within : address < center stop) :
        ∃ j, j < stop ∧ address = center j + 1 ∧ center (j + 1) = center j + 2 := by
      induction stop with
      | zero => omega
      | succ stop ih =>
          by_cases earlier : address < center stop
          · obtain ⟨j, done, atAddress, jump⟩ := ih earlier
            exact ⟨j, by omega, atAddress, jump⟩
          · have unequal : center stop ≠ address := by
              intro equal
              have check := inactive stop
              rw [equal, observed] at check
              contradiction
            have atAddress : address = center stop + 1 := by
              have limit : (active (center stop + 1)).toNat ≤ 1 := by
                cases active (center stop + 1) <;> decide
              have transition := step stop
              omega
            refine ⟨stop, by omega, atAddress, ?_⟩
            rw [step, ← atAddress, observed]
            simp [atAddress]
    obtain ⟨j, done, atAddress, jump⟩ := covered hops last
    refine ⟨j, ⟨done, atAddress, jump⟩, ?_⟩
    intro k ok
    apply increasing.injective
    have same := ok.2.1
    omega
  · rintro ⟨j, ⟨_, atAddress, jump⟩, _⟩
    have transition := step j
    rw [← atAddress] at transition
    cases result : active address
    · simp [result] at transition
      omega
    · rfl
