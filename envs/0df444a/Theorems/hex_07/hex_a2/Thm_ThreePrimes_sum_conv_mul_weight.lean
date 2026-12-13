-- Prove2me | Theorems.hex_07.hex_a2.Thm_ThreePrimes_sum_conv_mul_weight
-- name    : ThreePrimes.sum_conv_mul_weight
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:47.993222+00:00
-- url     : https://prove2.me/theorems/07a2b341-3b5d-5667-83fc-9068dd94c7a7
-- title:
--   Opening a Dirichlet convolution in a weighted sum
-- statement:
--   For arithmetic functions $f, g$, any $w : \mathbb N \to \mathbb C$ and $N \in \mathbb N$,
--   $$\sum_{1 \le n \le N} (f * g)(n)\, w(n) = \sum_{1 \le m \le N} f(m) \sum_{1 \le k \le N/m} g(k)\, w(mk).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ExpSums.lean#L109-L147

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_conv_mul_weight (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * w n =
      ∑ m ∈ Ioc 0 N, (f m : ℂ) * ∑ k ∈ Ioc 0 (N / m), (g k : ℂ) * w (m * k) := by sorry
