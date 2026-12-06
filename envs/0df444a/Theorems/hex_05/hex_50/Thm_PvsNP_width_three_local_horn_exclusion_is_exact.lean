-- Prove2me | Theorems.hex_05.hex_50.Thm_PvsNP_width_three_local_horn_exclusion_is_exact
-- name    : PvsNP.width_three_local_horn_exclusion_is_exact
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:21:58.472477+00:00
-- url     : https://prove2.me/theorems/0550a061-cdf4-5c6c-b8c5-30bed5b0d22c
-- title:
--   Width-three temporal Horn clauses exactly detect an excluded endpoint
-- statement:
--   Split a deterministic three-input local update into two implications with at most two positive premises each. Starting from the initial cell facts, add a negative query excluding one terminal symbol. The resulting theory is unsatisfiable exactly when that symbol is the actual computed value.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.width_three_local_horn_exclusion_is_exact {Site Symbol : Type}
    (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) (site : Site) (excluded : Symbol)
    (evolution : ℕ → Site → Symbol)
    (start : evolution 0 = initial)
    (advance : ∀ t i, evolution (t + 1) i =
      rule (evolution t (left i)) (evolution t i) (evolution t (right i))) :
    (¬ ∃ (cell : ℕ → Site → Symbol → Prop) (pair : ℕ → Site → Symbol → Symbol → Prop),
      (∀ i, cell 0 i (initial i)) ∧
      (∀ t < limit, ∀ i a b, cell t (left i) a → cell t i b → pair t i a b) ∧
      (∀ t < limit, ∀ i a b c, pair t i a b → cell t (right i) c →
        cell (t+1) i (rule a b c)) ∧ ¬ cell limit site excluded) ↔
    evolution limit site = excluded := by sorry
