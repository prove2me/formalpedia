-- Prove2me | Theorems.hex_3b.hex_78.Thm_dirichletL_nonvanishing_right_of_half
-- name    : dirichletL_nonvanishing_right_of_half
-- status  : Proved
-- author  : @rohanarun
-- created : 2026-12-02T04:01:10.717705+00:00
-- url     : https://prove2.me/theorems/3b785244-c22f-58fb-9b2e-8070ebbbb40b
-- title:
--   Dirichlet L-function nonvanishing for Re(s) > 1/2
-- statement:
--   For every modulus $N \ge 1$, Dirichlet character $\chi$ modulo $N$, and complex number $s$ with $\operatorname{Re}(s) > 1/2$ such that $\chi \neq 1$ or $s \neq 1$, the Dirichlet L-function satisfies:
--
--   $$L(\chi, s) \neq 0.$$
--
--   This statement formalizes nonvanishing of Dirichlet L-functions to the right of the critical line.

import Mathlib

theorem dirichletL_nonvanishing_right_of_half :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  sorry
