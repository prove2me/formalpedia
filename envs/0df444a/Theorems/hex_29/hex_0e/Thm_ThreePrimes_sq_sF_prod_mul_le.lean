-- Prove2me | Theorems.hex_29.hex_0e.Thm_ThreePrimes_sq_sF_prod_mul_le
-- name    : ThreePrimes.sq_sF_prod_mul_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:58.879984+00:00
-- url     : https://prove2.me/theorems/290eca74-4435-5446-b8b8-e77c141d4577
-- title:
--   Squarefree terms of the singular series
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. For every finite set $t$ of primes, with $q = \prod_{p \in t} p$, $\mathfrak s_N(q)^2\, q^3 \le 16$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L192-L210

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sq_sF_prod_mul_le (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    sF N (∏ p ∈ t, p) ^ 2 * ((∏ p ∈ t, p : ℕ) : ℝ) ^ 3 ≤ 16 := by sorry
