-- Prove2me | Theorems.hex_10.hex_fd.Thm_CohenSelfridge1975_theorem_2
-- name    : CohenSelfridge1975.theorem_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:42:58.727142+00:00
-- url     : https://prove2.me/theorems/10fd1e8a-fd17-5b80-a460-49c757b932bc
-- title:
--   Cohen and Selfridge: odd numbers that are neither 2^n + q nor ±(q − 2^n) for prime powers q
-- statement:
--   There is an odd natural number $x$ such that for every $n\ge 0$ and every prime power $q$ (a prime raised to a positive power),
--   $$x\ne 2^n+q,\qquad x+2^n\ne q,\qquad x+q\ne 2^n .$$
--   That is, $x$ is neither the sum nor the difference of a power of two and a prime power.
--
--   This is Theorem 2 of Cohen and Selfridge (1975), the result named in the paper's title.
--
--   **Formalization Note** "Prime power" is Mathlib's `IsPrimePow`; differences are written additively.
-- source:
--   F. Cohen, J. L. Selfridge, Not every number is the sum or difference of two prime powers, Math. Comp. 29 (1975), 79-81, DOI 10.1090/S0025-5718-1975-0376583-0, https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0376583-0/ p. 79, Theorem 2; proof pp. 80-81.

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.Basic

namespace CohenSelfridge1975
theorem theorem_2 :
    ∃ x : ℕ, Odd x ∧ ∀ n q : ℕ, IsPrimePow q →
      x ≠ 2 ^ n + q ∧ x + 2 ^ n ≠ q ∧ x + q ≠ 2 ^ n := by sorry
end CohenSelfridge1975
