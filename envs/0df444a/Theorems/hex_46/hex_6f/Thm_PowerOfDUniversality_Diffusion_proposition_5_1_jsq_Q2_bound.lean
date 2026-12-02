-- Prove2me | Theorems.hex_46.hex_6f.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_Q2_bound
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_jsq_Q2_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:21:27.219281+00:00
-- url     : https://prove2.me/theorems/466f1248-17a0-57b3-894f-eb0fc64cf0d4
-- title:
--   Proof of Proposition 5.1: $\sup_{s\le t}\bar Q_2^{N}(s)$ is stochastically bounded under JSQ
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems be given, with buffer $b\ge2$, parameter $\beta>0$ and level $k\ge2$, under which the ordinary JSQ policy has the diffusion limit (2.4). Run JSQ on the same primitives, and let $\bar Q^N_2(s)=Q^N_2(s)/\sqrt N$ be the diffusion-scaled number of servers with at least two tasks. Then for every $t\ge0$ and every sequence $c(N)\to\infty$,
--   $$\mathbb P\Bigl(\bar Q^N_2(s)\ge c(N)\ \text{for some } s\in[0,t]\Bigr)\longrightarrow0 .$$
--
--   In words, the process $\{\bar Q^N_2(s)\}_{s\le t}$ is stochastically bounded: on a finite horizon only $O_P(\sqrt N)$ servers hold more than one task. The proof of Proposition 5.1 uses this to show that overflow is negligible. An overflow under MJSQ$(n(N))$ requires $N-n(N)$ servers with at least $b\ge2$ tasks, which is far more than $O_P(\sqrt N)$.
--
--   **Formalization Note** JSQ is the rule `jsqPosition` run on the given primitives (`diffusionProcessRule`), and coordinate $2$ is $\bar Q_2$. The probability of the possibly non-measurable event is its outer measure.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1 (negligible overflow: 'the sequence of processes {Q̄_2^N(t)} is stochastically bounded'), Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Under JSQ only `O_P(√N)` servers have two or more tasks on a finite horizon** (proof of
Proposition 5.1, Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32: "the
sequence of processes `{Q̄_2^N(t)}` is stochastically bounded"). For JSQ run on the primitives of
a Halfin–Whitt sequence, under the JSQ diffusion limit, `P(∃ s ∈ [0, t], Q̄_2^N(s) ≥ c(N)) → 0`
for every `c(N) → ∞`. -/
theorem proposition_5_1_jsq_Q2_bound (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (t : ℝ) (ht : 0 ≤ t)
    (c : ℕ → ℝ) (hc : Tendsto c atTop atTop) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t,
      c N ≤ diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s 2}) atTop (𝓝 0) := by
  sorry

end PowerOfDUniversality.Diffusion
