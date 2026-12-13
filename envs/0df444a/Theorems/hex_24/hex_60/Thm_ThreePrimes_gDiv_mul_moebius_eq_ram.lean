-- Prove2me | Theorems.hex_24.hex_60.Thm_ThreePrimes_gDiv_mul_moebius_eq_ram
-- name    : ThreePrimes.gDiv_mul_moebius_eq_ram
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:53.715112+00:00
-- url     : https://prove2.me/theorems/246025a4-c1b6-511b-8f7d-167c99ff2361
-- title:
--   The Ramanujan sum as a convolution
-- statement:
--   For $q \ge 1$ and $N \in \mathbb N$, $\sum_{d \mid q,\ d \mid N} d\,\mu(q/d) = c_q(-N)$, the Ramanujan sum.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L78-L89

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.gDiv_mul_moebius_eq_ram {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((gDiv N * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) = ram q (-(N : ℤ)) := by sorry
