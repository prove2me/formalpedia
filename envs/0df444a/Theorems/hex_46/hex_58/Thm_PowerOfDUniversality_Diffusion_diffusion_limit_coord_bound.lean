-- Prove2me | Theorems.hex_46.hex_58.Thm_PowerOfDUniversality_Diffusion_diffusion_limit_coord_bound
-- name    : PowerOfDUniversality.Diffusion.diffusion_limit_coord_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:11.397407+00:00
-- url     : https://prove2.me/theorems/46589141-466a-513b-962b-d5698883aa27
-- title:
--   A process converging to the diffusion limit (2.4) has stochastically bounded coordinates on $[0,t]$
-- statement:
--   Let $X^N$, $N\ge1$, be processes with values in $\ell^1$ (sequences indexed by levels $i\ge0$), defined on probability spaces $(\Omega_N,\mathbb P_N)$, which converge weakly in $D_{\ell^1}[0,\infty)$ to the diffusion limit (2.4) of Theorem 2.4 with parameter $\beta$, level $k$ and initial law $\nu$. Assume that each $X^N$ is a measurable random path and almost surely $\ell^1$-càdlàg. Then for every level $i$, every horizon $t\ge0$ and every sequence $c(N)\to\infty$,
--
--   $$
--   \lim_{N\to\infty}\mathbb P_N\Bigl(X^N_i(s)\ge c(N)\ \text{for some } s\in[0,t]\Bigr)=0 .
--   $$
--
--   In particular $\sup_{s\le t}X^N_2(s)$ is stochastically bounded. This is the fact, "implied by the diffusion limit only", that the proof of Proposition 5.1 uses to show that the cumulative overflow of JSQ and of MJSQ$(n(N))$ is negligible.
--
--   **Formalization Note** Weak convergence is in the coupling form `HasDiffusionLimit24`.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1 (negligible overflow: 'the sequence of processes {Q̄_2^N(t)} is stochastically bounded ... implied by the diffusion limit only'), Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Coordinates of a process with the diffusion limit (2.4) are stochastically bounded on
compacts** (proof of Proposition 5.1, arXiv:1612.00723v2, p. 32: "the sequence of processes
`{Q̄_2^N(t)}` is stochastically bounded ... the above fact is implied by the diffusion limit
only"). If `X N` converges to (2.4) and is measurable with a.s. `ℓ¹`-càdlàg paths, then for
every coordinate `i`, horizon `t ≥ 0` and levels `c N → ∞`,
`P N (∃ s ∈ [0, t], c N ≤ X N (s) i) → 0`. -/
theorem diffusion_limit_coord_bound (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X : ∀ N, Ω N → ℝ → ℕ → ℝ) (hX : HasDiffusionLimit24 β k ν P X)
    (hXm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => X N ω t) (P N))
    (hXc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (X N ω))
    (i : ℕ) (t : ℝ) (ht : 0 ≤ t) (c : ℕ → ℝ) (hc : Tendsto c atTop atTop) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, c N ≤ X N ω s i}) atTop (𝓝 0) := by
  sorry

end PowerOfDUniversality.Diffusion
