-- Prove2me | Theorems.hex_15.hex_28.Thm_StochOptCoupling_corollary_2
-- name    : StochOptCoupling.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.833125+00:00
-- url     : https://prove2.me/theorems/15289296-f656-579b-b8fc-15cd0faaee75
-- title:
--   Corollary 2 (Extreme Points of Chains) — under min-closure extreme chains in a ⪯_C-closed compact convex M decompose link by link
-- statement:
--   Let $X$ be compact Polish, $C$ a min-closed cone satisfying the standing assumptions of Section 2, and $M\subseteq\Delta(X)$ compact, convex and closed under $\preceq_C$: $\mu\in M$ and $\nu\preceq_C\mu$ imply $\nu\in M$. For every chain $(\mu_0,\dots,\mu_n)$ the following are equivalent:
--
--   (a) $(\mu_i)$ is an extreme point of $\{(\tilde\mu_i)\in M^{n+1}:\tilde\mu_{i+1}\preceq_C\tilde\mu_i\}$;
--   (b) $\mu_0$ is an extreme point of $M$, and for each $i<n$, $\mu_{i+1}$ is an extreme point of $\{\tilde\mu\in M:\tilde\mu\preceq_C\mu_i\}$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: affine maps, convex sets and extreme points of subsets of Δ(X) (and of Δ(X)×Δ(X), Δ(X)^n) → defined through the mixture relation ρ = t µ + (1 − t) ν on the underlying measures (componentwise, with a common weight, for pairs and families); reason: Δ(X) is a convex subset of the space of signed measures, not a vector space; these are the usual notions in that space
--   - encoding: chains (µ_i)_{i=1}^n with n ≥ 1 → families m : Fin (n+1) → Δ(X), i.e. (µ_0, …, µ_n) for n ∈ ℕ; reason: n + 1 ranges over all positive lengths; the paper's µ_i is m (i − 1)
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Corollary 2 (Extreme Points of Chains)** (arXiv:2603.11448v1, Corollary 2, p. 17). Let `C` be
min-closed and `M ⊆ Δ(X)` compact, convex and closed under `⪯_C`. For a chain
`(μ_i)_{i=0}^{n}` (the paper's `(μ_i)_{i=1}^{n+1}`), the following are equivalent:
(a) it is an extreme point of `{(μ̃_i) ∈ M^{n+1} : μ̃_{i+1} ⪯_C μ̃_i}`;
(b) `μ_0` is an extreme point of `M` and each `μ_{i+1}` is an extreme point of
`{μ̃ ∈ M : μ̃ ⪯_C μ_i}`. -/
theorem corollary_2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (M : Set (ProbabilityMeasure X)) (hMc : IsCompact M)
    (hMconv : MixConvex IsMix M)
    (hMdown : ∀ μ ∈ M, ∀ ν : ProbabilityMeasure X, StochLE C (ν : Measure X) (μ : Measure X) → ν ∈ M)
    (n : ℕ) (m : Fin (n + 1) → ProbabilityMeasure X) :
    MixExtreme FamMix (chainSet C M n) m ↔
      (MixExtreme IsMix M (m 0) ∧
        ∀ i : Fin n, MixExtreme IsMix
          {μ' | μ' ∈ M ∧ StochLE C (μ' : Measure X) (m i.castSucc : Measure X)} (m i.succ)) := by sorry

end StochOptCoupling
