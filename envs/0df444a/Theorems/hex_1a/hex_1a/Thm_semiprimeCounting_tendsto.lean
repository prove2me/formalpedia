-- Prove2me | Theorems.hex_1a.hex_1a.Thm_semiprimeCounting_tendsto
-- name    : semiprimeCounting_tendsto
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T22:22:20.57811+00:00
-- url     : https://prove2.me/theorems/1a1ad0f6-aa2c-4471-a798-f27e00f07c0d
-- title:
--   The semiprime counting function tends to infinity
-- statement:
--   $$\mathrm{Tendsto}\ \pi_2\ \mathrm{atTop}\ \mathrm{atTop},$$
--   i.e. for every bound $b$ there is $N$ such that $n \ge N \Rightarrow \pi_2(n)
--   \ge b$: there are arbitrarily many semiprimes.
--
--   There are infinitely many semiprimes, so $\pi_2$ is unbounded; being monotone
--   (`semiprimeCounting_monotone`), it therefore tends to infinity along
--   `atTop`. The proof obtains unboundedness from the ordinary prime counting
--   function: $\pi(x) \to \infty$, and $\pi(n/2) \le \pi_2(n)$
--   (`semiprimeCounting_half_primeCounting`), so once $\pi$ exceeds $b$ at some
--   $a$, all $n \ge 2a$ satisfy $\pi_2(n) \ge \pi(n/2) \ge \pi(a) \ge b$. The
--   asymptotic $\pi_2(n) \sim n\log\log n / \log n$ requires the prime number
--   theorem and is out of scope; this target records only unboundedness.
--
--   **Formalization.** `Filter.tendsto_atTop_mono` with the inequality
--   `semiprimeCounting_half_primeCounting` first (its signature takes the pointwise
--   bound before the `Tendsto` goal); the residual goal is
--   `Filter.tendsto_atTop` on $\pi$, opened with `Filter.tendsto_atTop.mp
--   Nat.tendsto_primeCounting b` and `Filter.eventually_atTop` to extract the
--   threshold $a$; then repackage with `Filter.eventually_atTop` at the witness
--   $2 \cdot a$, using `by omega` to pass from $n \ge 2a$ to $n/2 \ge a$.
--
--   **Reuse.** A two-step reduction through `semiprimeCounting_half_primeCounting`
--   and Mathlib's `Nat.tendsto_primeCounting` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definition `semiprimeCounting` (p2m:definition/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a), mirroring `Nat.primeCounting`. Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors); https://oeis.org/A066263

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d6.hex_94.Thm_semiprimeCounting_half_primeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d6.hex_94.Thm_semiprimeCounting_half_primeCounting

theorem semiprimeCounting_tendsto :
    Filter.Tendsto semiprimeCounting Filter.atTop Filter.atTop := by
  sorry
