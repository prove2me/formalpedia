-- Prove2me | Theorems.hex_1e.hex_7b.Thm_ThreePrimes_norm_sum_log_e_mul_distInt_le
-- name    : ThreePrimes.norm_sum_log_e_mul_distInt_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:48.761754+00:00
-- url     : https://prove2.me/theorems/1e7b0397-8591-5783-9e28-7dc320613572
-- title:
--   The log-weighted geometric sum is ≪ log X / ‖β‖
-- statement:
--   For $X \in \mathbb N$ and $\beta \in \mathbb R$,
--   $$\Big|\sum_{1 \le n \le X} \log n\; e(n\beta)\Big| \cdot 2\|\beta\| \le 2\log(X + 1).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ExpSums.lean#L95-L107

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.norm_sum_log_e_mul_distInt_le (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ * (2 * distInt β) ≤ 2 * Real.log (X + 1) := by sorry
