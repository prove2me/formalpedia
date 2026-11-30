-- Prove2me | Theorems.hex_3e.hex_15.Thm_IdentityTesting39_ExactRadius_head_normalize
-- name    : IdentityTesting39.ExactRadius.head_normalize
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:52.525112+00:00
-- url     : https://prove2.me/theorems/3e151f92-cd8d-4651-a1d2-704c7bab417f
-- title:
--   Exact head normalization of independent tail laws on the strict-excess event
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$ with a distinguished head label $i_0$ and tail $T=\iota\setminus\{i_0\}$, let $\varepsilon\in\mathbb R$ and $n>0$. Let $(U_i)_{i\in T}$ be independent nonnegative random variables with finite second moments, laws $\mu_i$, means $r_i$ and variances $v_i$, and put
--
--   $$\beta=\sum_{i\in T}r_i,\qquad V=\sum_{i\in T}v_i,\qquad r_{i_0}=1-\beta .$$
--
--   Assume $\beta<1$, that $\Pr\bigl(\sum_{i\in T}(U_i-q_i)_+\le\varepsilon\bigr)\le a$ and $a+V/(1-\beta)^2<1$, that the product of the scalar Poisson mixtures $\mathbb E\,\mathrm{Poi}(nU_i)$ ($i\in T$) together with $\mathrm{Poi}(n(1-\beta))$ at the head is within total variation $b$ of $\mathrm{Poi}(nr)$, and that $\operatorname{TV}(\mathrm{Poi}(nr),\mathrm{Poi}(nq))\le c$.
--
--   Let $S=\sum_{i\in T}U_i$ and normalize each draw by $p_i=U_i$ on $T$ and $p_{i_0}=1-S$. Then the law $\pi$ of $p$ conditioned on the event $\{S\le1,\ \sum_{i\in T}(U_i-q_i)_+>\varepsilon\}$ is a prior on probability vectors, supported on strict alternatives $\operatorname{TV}(p,q)>\varepsilon$, and
--
--   $$\operatorname{TV}\Bigl(\mathbb E_{p\sim\pi}\mathrm{Poi}(np),\ \mathrm{Poi}(nq)\Bigr)\le a+\frac{V}{(1-\beta)^2}+\sqrt{\frac{nV}{1-\beta}}+b+c .$$
--
--   This is the exact normalization step of §6.3: the head coordinate absorbs the fluctuating tail mass, and tail excess beyond $\varepsilon$ certifies the strict alternative through the branch identity (7).
--
--   **Formalization Note** The tail laws are coordinates of `Measure.pi μ` with $\mu_{i_0}=\delta_0$; the prior is stated existentially.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.3 last paragraph (printed p.9, PDF p.10): normalization S = Σ_tail U_i, p_0 = 1 − S, P(S>1) ≤ V'/(1−β')², head-mean change ≤ sqrt(nV')/(1−β'), conditioning on the strict event via (7)

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.3, printed p.9: exact normalization through the head coordinate, conditioned on the
strict-excess event. -/
theorem head_normalize {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n : ℝ) (i₀ : ι) (μ : ι → Measure ℝ)
    (hq : ProbabilityVector q) (hn : 0 < n)
    (hμ₀ : μ i₀ = Measure.dirac 0)
    (hμ : ∀ i, i ≠ i₀ → NonnegativeSecondMomentLaw (μ i)) (a b c : ℝ) :
    let β := ∑ i ∈ Finset.univ.erase i₀, scalarMean (μ i)
    let V := ∑ i ∈ Finset.univ.erase i₀, scalarVariance (μ i)
    let r : ι → ℝ := fun i => if i = i₀ then 1 - β else scalarMean (μ i)
    β < 1 →
    (Measure.pi μ {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤ a →
    a + V/(1-β)^2 < 1 →
    MarkovChainCLT.tvDist
      (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
        else scalarPoissonMixture n (μ i))) (poissonExperiment n r) ≤ b →
    MarkovChainCLT.tvDist (poissonExperiment n r) (poissonExperiment n q) ≤ c →
    ∃ π : Measure (ι → ℝ), NormalizedPrior π ∧
      (∀ᵐ p ∂π, ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q) ∧
      MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n q) ≤
        a + V/(1-β)^2 + Real.sqrt (n*V/(1-β)) + b + c := by sorry

end IdentityTesting39.ExactRadius
