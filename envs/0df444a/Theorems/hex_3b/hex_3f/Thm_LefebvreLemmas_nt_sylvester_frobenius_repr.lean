-- Prove2me | Theorems.hex_3b.hex_3f.Thm_LefebvreLemmas_nt_sylvester_frobenius_repr
-- name    : LefebvreLemmas.nt_sylvester_frobenius_repr
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:06:00.610787+00:00
-- url     : https://prove2.me/theorems/3b3f6024-cebf-5ea3-83ee-874a34195d37
-- title:
--   Sylvester frobenius repr
-- statement:
--   Let $a, b \ge 1$ be coprime integers. Every integer $n \ge (a-1)(b-1)$ can be written as $n = ax + by$ with $x, y \in \mathbb{N}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   J. J. Sylvester, Problem 7382, Mathematical Questions with their Solutions from the Educational Times 41 (1884), 21

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Sylvester's coin problem, representability.** If `a, b ≥ 1` are coprime, every `n ≥ (a - 1)(b - 1)` is of the form `ax + by` with `x, y ∈ ℕ`. -/
theorem nt_sylvester_frobenius_repr (a b : ℕ) (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hn : (a - 1) * (b - 1) ≤ n) : ∃ x y : ℕ, a * x + b * y = n := by
  sorry

end LefebvreLemmas
