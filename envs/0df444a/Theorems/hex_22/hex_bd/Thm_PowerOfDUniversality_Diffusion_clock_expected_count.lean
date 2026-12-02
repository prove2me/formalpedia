-- Prove2me | Theorems.hex_22.hex_bd.Thm_PowerOfDUniversality_Diffusion_clock_expected_count
-- name    : PowerOfDUniversality.Diffusion.clock_expected_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:01.572643+00:00
-- url     : https://prove2.me/theorems/22bdba9b-c9cd-598b-af26-781989835d08
-- title:
--   Expected number of Poisson clock points in $[0,t]$ is at most $e\rho(t+1)$
-- statement:
--   Let $E_1,E_2,\dots$ be i.i.d. exponential random variables with rate $\rho>0$ (the interarrival times of the uniformizing Poisson clock, whose rate is $\rho=\lambda(N)+N$), and let $S_n=E_1+\dots+E_n$ be the clock epochs. For every $t\ge0$,
--
--   $$\sum_{n\ge1}\mathbb P(S_n\le t)\;\le\;e\,\rho\,(t+1).$$
--
--   The left side is the expected number of clock events in $[0,t]$. Since the number $A^N(t)$ of arrivals up to time $t$ is at most the number of clock events, this gives $\mathbb E[A^N(t)]\le e(\lambda(N)+N)(t+1)$, the quantitative form of the tightness of $A^N(T)/N$ used in the proof of Proposition 5.1 to control the number of differing decisions between JSQ$(d(N))$ and JSQ$(n(N),d(N))$.
--
--   **Formalization Note** The clock is the product measure of countably many copies of $\mathrm{Exp}(\rho)$ on $\mathbb R^{\mathbb N}$; coordinate $0$ is unused and $S_n$ sums coordinates $1,\dots,n$. The probabilities are summed in $[0,\infty]$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1 (display (5.1) and the tightness of A^N(T)/N)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Expected number of clock points on a finite horizon** (the bound behind the tightness of
`A^N(T)/N` in the proof of Proposition 5.1, Mukherjee, Borst, van Leeuwaarden & Whiting,
arXiv:1612.00723v2, p. 32). For i.i.d. `Exp(ρ)` interarrival times `E₁, E₂, …` with partial sums
`S_n = E₁ + ⋯ + E_n`, the expected number of points `S_1, S_2, …` in `[0, t]`,
`∑_{n ≥ 1} P(S_n ≤ t)`, is at most `e ρ (t + 1)`. -/
theorem clock_expected_count (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) :
    ∑' r : ℕ, (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure ρ)
      {e | BellWilliams2001.ThresholdPolicy.partialSum e (r + 1) ≤ t} ≤
      ENNReal.ofReal (Real.exp 1 * ρ * (t + 1)) := by sorry

end PowerOfDUniversality.Diffusion
