-- Prove2me | Theorems.hex_2a.hex_49.Thm_ThreePrimes_norm_sum_res_sub_le
-- name    : ThreePrimes.norm_sum_res_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:48.833548+00:00
-- url     : https://prove2.me/theorems/2a49b981-00a4-511c-9509-8c1029f845e4
-- title:
--   Exponential sums over one residue class by partial summation
-- statement:
--   Let $q, b, N \in \mathbb N$, $\beta \in \mathbb R$, and suppose $|\psi(m; q, b) - m/\varphi(q)| \le E$ for all $m \le N$. With $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$,
--   $$\Big|\sum_{1 \le n \le N,\ n \equiv b \ (q)} \Lambda(n)e(n\beta) - \frac{T(N, \beta)}{\varphi(q)}\Big| \le E\,(1 + 2\pi|\beta|N).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/MajorArcs.lean#L113-L157

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.norm_sum_res_sub_le (q : ℕ) (b : ℕ) (N : ℕ) (β : ℝ) {E : ℝ}
    (hE : ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ E) :
    ‖∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β‖ ≤ E * (1 + 2 * Real.pi * |β| * N) := by sorry
