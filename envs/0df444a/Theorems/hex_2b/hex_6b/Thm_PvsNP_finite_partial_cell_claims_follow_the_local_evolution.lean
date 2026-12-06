-- Prove2me | Theorems.hex_2b.hex_6b.Thm_PvsNP_finite_partial_cell_claims_follow_the_local_evolution
-- name    : PvsNP.finite_partial_cell_claims_follow_the_local_evolution
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:43.825413+00:00
-- url     : https://prove2.me/theorems/2b6b7d25-f8e0-519c-a8b1-d6e9279f7372
-- title:
--   Partial cell claims suffice to certify a finite observation
-- statement:
--   In a finite run of a local evolution, a certificate can assert individual cell values and omit others. Every asserted value is correct if the time-zero assertions hold and each later assertion follows from all compatible completions of the previous assertions at its listed parent cells.
-- source:
--   Local soundness for partial-valued tableaux, in the style of nonrelational abstract interpretation.

import Mathlib

theorem PvsNP.finite_partial_cell_claims_follow_the_local_evolution {Position Symbol Slot : Type}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (actual : ℕ → Position → Symbol) (claim : ℕ → Position → Option Symbol) (limit : ℕ)
    (step : ∀ t a, actual (t + 1) a = rule t a (fun k => actual t (parents t a k)))
    (base : ∀ a s, claim 0 a = some s → actual 0 a = s)
    (localCheck : ∀ t < limit, ∀ a s, claim (t + 1) a = some s →
      ∀ word : Slot → Symbol,
        (∀ k v, claim t (parents t a k) = some v → word k = v) →
        rule t a word = s) :
    ∀ t ≤ limit, ∀ a s, claim t a = some s → actual t a = s := by sorry
