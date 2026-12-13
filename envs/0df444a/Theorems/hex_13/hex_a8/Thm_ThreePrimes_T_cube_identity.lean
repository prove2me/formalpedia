-- Prove2me | Theorems.hex_13.hex_a8.Thm_ThreePrimes_T_cube_identity
-- name    : ThreePrimes.T_cube_identity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:10.33596+00:00
-- url     : https://prove2.me/theorems/13a8b25d-ca3d-5e97-a003-5dd96bcf7c77
-- title:
--   The circle identity for T(N, β)
-- statement:
--   With $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$ and $K_3(N) = \#\{(a, b, c) \in [1, N]^3 : a + b + c = N\}$, if $M > 2N$ then for every $\theta \in \mathbb R$
--   $$\sum_{0 \le j < M} T(N, j/M - \theta)^3\, e\big(-N(j/M - \theta)\big) = M\,K_3(N).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleShift.lean#L59-L94

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.T_cube_identity {N M : ℕ} (hM : 2 * N < M) (θ : ℝ) :
    ∑ j ∈ range M, T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) = M * K3 N := by sorry
