-- Prove2me | Theorems.hex_28.hex_6a.Thm_ThreePrimes_sF_prime
-- name    : ThreePrimes.sF_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:47.881019+00:00
-- url     : https://prove2.me/theorems/286ab1c2-171b-531e-a3b5-9ee26430e6f0
-- title:
--   The singular series at a prime
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. For a prime $p$,
--   $$\mathfrak s_N(p) = \frac{1 - p\,[p \mid N]}{(p - 1)^3}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L126-L143

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sF_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    sF N p = (1 - if p ∣ N then (p : ℝ) else 0) / ((p : ℝ) - 1) ^ 3 := by sorry
