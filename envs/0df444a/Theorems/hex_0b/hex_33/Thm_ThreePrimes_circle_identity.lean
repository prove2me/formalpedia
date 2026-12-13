-- Prove2me | Theorems.hex_0b.hex_33.Thm_ThreePrimes_circle_identity
-- name    : ThreePrimes.circle_identity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.489834+00:00
-- url     : https://prove2.me/theorems/0b332eaf-5eba-52f7-8617-4f1df23da38a
-- title:
--   The discrete circle method identity
-- statement:
--   With $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$ and $R(N) = \sum_{a + b + c = N,\ a, b, c \ge 1} \Lambda(a)\Lambda(b)\Lambda(c)$, if $M > 2N$ then
--   $$M\,R(N) = \sum_{0 \le j < M} S(N, j/M)^3\, e(-Nj/M).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean#L108-L142

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.circle_identity {N M : ℕ} (hM : 2 * N < M) :
    (M : ℂ) * R N = ∑ j ∈ range M, S N (j / M) ^ 3 * e (-(N * j / M)) := by sorry
