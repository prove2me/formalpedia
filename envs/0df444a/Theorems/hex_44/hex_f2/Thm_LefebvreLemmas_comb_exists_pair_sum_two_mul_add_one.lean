-- Prove2me | Theorems.hex_44.hex_f2.Thm_LefebvreLemmas_comb_exists_pair_sum_two_mul_add_one
-- name    : LefebvreLemmas.comb_exists_pair_sum_two_mul_add_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:26.527481+00:00
-- url     : https://prove2.me/theorems/44f221e0-ea5f-5d6b-a3f6-67f56b87dd7b
-- title:
--   Sum pair pigeonhole
-- statement:
--   If $S \subseteq \{1,\dots,2n\}$ and $|S| > n$, then there are distinct $a, b \in S$ with $a + b = 2n+1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_pair_sum_two_mul_add_one (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b = 2 * n + 1 := by sorry
end LefebvreLemmas
