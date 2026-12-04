-- Prove2me | Theorems.hex_28.hex_a3.Thm_CohenSelfridge1975_odd_below_two_pow_18
-- name    : CohenSelfridge1975.odd_below_two_pow_18
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:42:46.913374+00:00
-- url     : https://prove2.me/theorems/28a3942e-71bf-5ab4-85a9-dc6428658131
-- title:
--   Every odd number below $2^{18}$ is $2^n+p$, $p-2^n$ or $2^n-p$
-- statement:
--   Every odd natural number $M<2^{18}=262144$ is a sum or difference of a power of two and a prime: there are $n\ge0$ and a prime $p$ with
--   $$M=2^n+p\quad\text{or}\quad M+2^n=p\quad\text{or}\quad M+p=2^n .$$
--
--   This is the computation reported in the abstract and on p. 79 of Cohen and Selfridge (1975).
-- source:
--   F. Cohen, J. L. Selfridge, Not every number is the sum or difference of two prime powers, Math. Comp. 29 (1975), 79-81, DOI 10.1090/S0025-5718-1975-0376583-0, https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0376583-0/ abstract and p. 79 (computation for M < 2^18).

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.Basic

namespace CohenSelfridge1975
theorem odd_below_two_pow_18 :
    ∀ M : ℕ, Odd M → M < 2 ^ 18 →
      ∃ n p : ℕ, p.Prime ∧ (M = 2 ^ n + p ∨ M + 2 ^ n = p ∨ M + p = 2 ^ n) := by sorry
end CohenSelfridge1975
