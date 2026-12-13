-- Prove2me | Theorems.hex_46.hex_c7.Thm_ThreePrimes_abs_sF_le
-- name    : ThreePrimes.abs_sF_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:59.591997+00:00
-- url     : https://prove2.me/theorems/46c70ebe-4a26-52d1-9194-73da6afaf502
-- title:
--   The terms of the singular series are ≤ 1/φ(q)²
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. For all $N, q$, $|\mathfrak s_N(q)| \le 1/\varphi(q)^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L114-L124

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_sF_le (N q : ℕ) : |sF N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by sorry
