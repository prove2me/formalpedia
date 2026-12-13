-- Prove2me | Theorems.hex_2e.hex_84.Thm_ThreePrimes_exists_norm_LSeries_vmLog_one_le
-- name    : ThreePrimes.exists_norm_LSeries_vmLog_one_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:25.779498+00:00
-- url     : https://prove2.me/theorems/2e84d886-eb55-5265-acdd-c9bd8b2bfdae
-- title:
--   Σ Λ(n)(log n)^k n^(−s) away from the real axis
-- statement:
--   For $k \in \mathbb N$ there is $M > 0$ with
--   $$\Big|\sum_n \frac{\Lambda(n)(\log n)^k}{n^s}\Big| \le M\Big((1 + \log|s|)^3(\operatorname{Re} s - 1)^{-3/4}\Big)^{k+1}$$
--   for all $1 < \operatorname{Re} s \le 2$, $|\operatorname{Im} s| \ge 1$.
--
--   _Role:_ from the classical $\zeta^3(\sigma)|\zeta(\sigma + it)|^4|\zeta(\sigma + 2it)| \ge 1$ argument.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaDBound.lean#L53-L117

import Mathlib
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_vmLog_one_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by sorry
