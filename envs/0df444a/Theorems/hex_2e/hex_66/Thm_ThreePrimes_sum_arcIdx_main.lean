-- Prove2me | Theorems.hex_2e.hex_66.Thm_ThreePrimes_sum_arcIdx_main
-- name    : ThreePrimes.sum_arcIdx_main
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:27.510312+00:00
-- url     : https://prove2.me/theorems/2e6601f6-4890-55ca-88d7-c74688aaf78a
-- title:
--   Summing the main terms over the major arcs
-- statement:
--   With $\mathcal I_P$ the reduced fractions $a/q$, $1 \le q \le P$ (`arcIdx`), $c(q) = \mu(q)/\varphi(q)$ and $c_q$ the Ramanujan sum,
--   $$\sum_{(q, a) \in \mathcal I_P} c(q)^3 e(-Na/q) = \sum_{1 \le q \le P} c(q)^3\, c_q(-N).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Assembly.lean#L52-L62

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.sum_arcIdx_main (N P : ℕ) :
    ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * ((x.2 : ℝ) / x.1))) =
      ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ)) := by sorry
