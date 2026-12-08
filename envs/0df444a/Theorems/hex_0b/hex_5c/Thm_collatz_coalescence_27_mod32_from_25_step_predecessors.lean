-- Prove2me | Theorems.hex_0b.hex_5c.Thm_collatz_coalescence_27_mod32_from_25_step_predecessors
-- name    : collatz_coalescence_27_mod32_from_25_step_predecessors
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:38:46.220583+00:00
-- url     : https://prove2.me/theorems/0b5c8ff2-1d4b-5c7c-bd17-e1cf1fa4d565
-- title:
--   Smaller Collatz meetings in the 27 modulo 32 branch through 34 ternary classes
-- statement:
--   Let $n\ge1358954496$ be congruent to $27$ modulo $32$. Assume its ternary residue lies in one of the nine listed classes modulo $2187$ or one of the 25 classes modulo $19683$. There is a positive $k<n$ whose ordinary Collatz orbit meets the orbit of $n$. The meeting occurs after 25 steps from $k$ and after either two or seven steps from $n$.
-- source:
--   Exact computed progressions for the open classical 27 modulo 32 residual https://prove2.me/theorems/2282313c-4870-5743-9e8b-032e36eb8444. Uses the orbit-merger sieve pattern in David Bařina, Improved verification limit for the convergence of the Collatz conjecture, J. Supercomputing (2025), Sections 3.2–3.3, https://doi.org/10.1007/s11227-025-07337-0.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_coalescence_27_mod32_from_25_step_predecessors (n : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hr : n % 2187 ∈ ([51, 645, 666, 726, 816, 897, 1260, 1341, 1674] : List ℕ) ∨
          n % 19683 ∈ ([673, 894, 2595, 3306, 3729, 6276, 7045, 7977, 8746, 9111, 9457, 9880, 10236, 12427, 12504, 13455, 14128, 14205, 15262, 16146, 16387, 16425, 18126, 18655, 19260] : List ℕ)) :
    ∃ k a : ℕ, 0 < k ∧ k < n ∧ (a = 2 ∨ a = 7) ∧
      collatzStep^[a] n = collatzStep^[25] k := by sorry
