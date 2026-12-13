-- Prove2me | Theorems.hex_25.hex_23.Thm_ThreePrimes_exists_norm_sum_vmSubLog_le_of_le
-- name    : ThreePrimes.exists_norm_sum_vmSubLog_le_of_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:50.038695+00:00
-- url     : https://prove2.me/theorems/2523de8e-8a6d-5798-8c31-3046f61e0ff3
-- title:
--   Partial sums of (Λ(n) − 1)(log n)^k up to m ≤ y
-- statement:
--   Let $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`). For $k \in \mathbb N$ there is $C > 0$ such that for all $y \ge e$ and natural $m \le y$,
--   $$\Big|\sum_{1 \le n \le m} v_k(n)\Big| \le C\,y\,(\log y)^{15(k+1)/16}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNT.lean#L26-L65

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_le_of_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, Real.exp 1 ≤ y → ∀ m : ℕ, (m : ℝ) ≤ y →
      ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by sorry
