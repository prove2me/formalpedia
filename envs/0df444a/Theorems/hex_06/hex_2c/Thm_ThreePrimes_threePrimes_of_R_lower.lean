-- Prove2me | Theorems.hex_06.hex_2c.Thm_ThreePrimes_threePrimes_of_R_lower
-- name    : ThreePrimes.threePrimes_of_R_lower
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:46.421746+00:00
-- url     : https://prove2.me/theorems/062c5434-6362-5b5d-ba8f-8c6b68d591a9
-- title:
--   A lower bound R(N) ≫ N² gives three primes
-- statement:
--   With $R(N) = \sum_{a + b + c = N,\ a, b, c \ge 1} \Lambda(a)\Lambda(b)\Lambda(c)$: if there are $c > 0$ and $N_0$ with $R(N) \ge cN^2$ for all odd $N \ge N_0$, then every sufficiently large odd number is a sum of three primes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L228-L264

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.threePrimes_of_R_lower
    (h : ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N) :
    ThreePrimesStatement := by sorry
