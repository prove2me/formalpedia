-- Prove2me | solution 1 for Sublemma.MO.mo_182948
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:24.022706+00:00
-- url     : https://prove2.me/submissions/4420bb91-65ef-4610-920d-903694654aeb

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

set_option autoImplicit false

theorem solution : ∀ n : ℕ, ∀ f : ℕ → Bool,
    (∃ i ≤ n, f i = true) → (∃ j ≤ n, f j = false) →
    ∃ k < n, f k ≠ f (k + 1) := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra hcon
  push Not at hcon
  have hconst : ∀ k, k ≤ n → f k = f 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hcon k (by omega), ih (by omega)]
  have h1 := hconst i hi
  have h2 := hconst j hj
  rw [hfi] at h1
  rw [hfj, ← h1] at h2
  exact Bool.false_ne_true h2
