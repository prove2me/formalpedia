-- Prove2me | Theorems.hex_36.hex_72.Thm_ThreePrimes_sum_e_int_mul_div
-- name    : ThreePrimes.sum_e_int_mul_div
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.37405+00:00
-- url     : https://prove2.me/theorems/3672351a-d2f5-593f-8145-295e3d128875
-- title:
--   Orthogonality of the M-th roots of unity
-- statement:
--   For $M \ge 1$ and $k \in \mathbb Z$, with $e(x) = e^{2\pi i x}$,
--   $$\sum_{0 \le j < M} e(kj/M) = \begin{cases} M & M \mid k,\\ 0 & \text{otherwise.}\end{cases}$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean#L61-L78

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.sum_e_int_mul_div {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, e (k * j / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by sorry
