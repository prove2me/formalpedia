-- Prove2me | Theorems.hex_25.hex_9c.Thm_PersuadeLearn_theorem_1
-- name    : PersuadeLearn.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:26.956576+00:00
-- url     : https://prove2.me/theorems/259c374e-c8ff-5081-8b55-fe296addd476
-- title:
--   Theorem 1 — Blackwell order preserving martingales have an optimal interval stopping rule
-- statement:
--   Let $X$ be a Markovian martingale on $[0,1]$ with $X_1\sim\mu_1$, mean $\pi=E[X_1]<l$, transition kernels $\sigma_t$, horizon $T\in\mathbb N\cup\{\infty\}$, and admissible weights $w$. If $X$ is Blackwell order preserving, then some interval stopping rule $\tau\in\mathcal T$ is optimal for the sender: its utility $\sum_tP[\tau=t]w_t$ is at least that of every randomized, history-dependent stopping rule satisfying the incentive constraint (1). In particular the supremum $V^*$ in (2) is attained, also for $T=\infty$.
--
--   Differences from the source:
--   - reading: theorem sentence silent on the prior; standing assumption π < l (p. 7) → hypothesis ∫x dμ_1 < l; reason: π = E[X_1] by the martingale property; the paper's standing assumption, needed (with π > l the optimum may stop everything at t = 1 with mean ≠ l)
--   - reading: w_t "a decreasing sequence" with w_{T+1} = 0 → w nonnegative and nonincreasing on the horizon, and w_t → 0 when T = ∞; reason: Example 1 allows w_2 = w_1; w_{T+1} = 0 with T = ∞ is the limit condition
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: martingale X with kernels σ_t and randomized stopping rules τ_t(x_1,…,x_t) → path law built by Ionescu–Tulcea from X_1 ∼ μ_1 and σ_t; τ_t a measurable [0,1]-valued function of the path depending only on X_1,…,X_t; P(τ = t) and the law of X_t on {τ = t} via the survival product; reason: same objects; the joint law of (τ, X) is determined by the hazards τ_t
--   - encoding: Blackwell order on positive measures via normalization → existence of a mean-preserving kernel κ with κ ∘ μ = ν; reason: equivalent for positive finite measures
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Theorem 1, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Theorem 1 (arXiv:2407.13964v1, Theorem 1, p. 14 (PDF 14)). If `X = (X_t)_{t=1,…,T}` is a
Blackwell order preserving martingale, then there exists an optimal interval stopping rule for
the sender: some interval stopping rule (Definition 3) in `𝒯` attains
`V* = sup_{τ ∈ 𝒯} ∑_t P[τ = t] w_t` over all randomized, history-dependent stopping rules
satisfying (1). This holds for every horizon `T ∈ ℕ ∪ {∞}` (for `T = ∞` the supremum in (2) is a
maximum, p. 14), every initial law `μ_1` with mean `π < l` and every admissible weight sequence.

**Formalization Note.** `π = E[X_1]` is the first moment of `μ_1` (the martingale starts at
`X_0 = δ_π`); `π < l` is the paper's standing assumption (p. 7). Weights are nonnegative,
nonincreasing, and tend to `0` when `T = ∞` (the `w_{T+1} = 0` convention). Conditions (1) and
Definition 3 (iii) are read multiplicatively, so periods with `P(τ = t) = 0` are allowed. -/
theorem theorem_1 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (hπ : firstMoment μ₁ < l) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    ∃ τ, IsIntervalRule l μ₁ σ T τ ∧ IsOptimalRule l μ₁ σ T w τ := by sorry

end PersuadeLearn
