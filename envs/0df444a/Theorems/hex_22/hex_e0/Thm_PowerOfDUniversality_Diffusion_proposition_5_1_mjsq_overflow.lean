-- Prove2me | Theorems.hex_22.hex_e0.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_mjsq_overflow
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_mjsq_overflow
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:06:33.471806+00:00
-- url     : https://prove2.me/theorems/22e0be11-6765-5881-9af0-3c2179e6bfb9
-- title:
--   Proof of Proposition 5.1: MJSQ$(n(N))$ overflow on $[0,t]$ is negligible
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems be given, with buffer $b\ge2$ and parameter $\beta>0$, under which the ordinary JSQ policy has the diffusion limit (2.4), and let $n(N)/\sqrt N\to0$. Run MJSQ$(n(N))$ on the same primitives, and let $L^{N}(s)$ be the number of tasks it has discarded up to time $s$. Then for every $t\ge0$,
--   $$\mathbb P\bigl(L^{N}(s)\ge1\ \text{for some } s\in[0,t]\bigr)\longrightarrow0\qquad(N\to\infty).$$
--
--   This is the negligible-overflow step of the proof of Proposition 5.1. An overflow under MJSQ$(n(N))$ requires $N-n(N)$ servers to hold $b\ge2$ tasks. On the diffusion scale, however, only $O_P(\sqrt N)$ servers have more than one task on any finite horizon. Together with Corollary 3.3, negligible overflow lets the sandwich between JSQ and MJSQ$(n(N))$ control every CJSQ$(n(N))$ scheme.
--
--   **Formalization Note** $L^N(s)$ is `lossAfterRule` evaluated at the number of clock events in $[0,s]$ (`renewalCount` of the partial sums of the interarrival times). The probability of the possibly non-measurable event is its outer measure.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claims (i)-(ii) (MJSQ(n(N)) as JSQ with N-n(N) servers; negligible overflow L^N(t) -> 0; Corollary 3.3), and Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Negligible overflow under MJSQ(n(N))** (proof of Proposition 5.1, p. 32, Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2: "the cumulative overflow is negligible, i.e.
`L^N(t) → 0` in probability ... the same holds for the MJSQ(n(N)) scheme"). With buffer `b ≥ 2`,
`n(N)/√N → 0` and the JSQ diffusion limit, the probability that MJSQ(n(N)), run on the primitives
of a Halfin–Whitt sequence, discards at least one task during `[0, t]` tends to `0`. -/
theorem proposition_5_1_mjsq_overflow (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, 1 ≤ lossAfterRule b N (mjsqPosition (n N))
      (Q₀ N ω) (M N ω) (BellWilliams2001.ThresholdPolicy.renewalCount
        (BellWilliams2001.ThresholdPolicy.partialSum (E N ω)) s).toNat}) atTop (𝓝 0) := by
  sorry

end PowerOfDUniversality.Diffusion
