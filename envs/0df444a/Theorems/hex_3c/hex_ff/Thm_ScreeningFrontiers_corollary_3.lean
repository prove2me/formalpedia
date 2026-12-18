-- Prove2me | Theorems.hex_3c.hex_ff.Thm_ScreeningFrontiers_corollary_3
-- name    : ScreeningFrontiers.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:42.225402+00:00
-- url     : https://prove2.me/theorems/3cff8e7c-8844-5424-8497-f948161c710c
-- title:
--   Corollary 3 — pure bundling under stochastic ratio-monotonicity, and comparative statics of the price
-- statement:
--   In the multidimensional bundling model with grand-bundle value $t=v^{\bar b}$ (admissible density on $[\underline t,\overline t]$, $\underline t>0$), ratio vector $v/v^{\bar b}$ stochastically nondecreasing in $t$, and conditional weight $E[\lambda\mid v]=\Lambda(v^{\bar b})$ redistributive: (i) some pure-bundling mechanism is optimal among all stochastic mechanisms (IC and IR on the support of the value distribution); (ii) for every redistributive $\tilde\Lambda$ with $\int_z^1\Lambda(F^{-1}(s))ds\le\int_z^1\tilde\Lambda(F^{-1}(s))ds$ for all $z\in[0,1]$, the set of optimal grand-bundle prices under $\tilde\Lambda$ is below that under $\Lambda$ in the strong set order.
--
--   Differences from the source:
--   - encoding: E[λ | v] = E[λ | v^b̄], continuous and nonincreasing in v^b̄ → the conditional welfare weight is a function Λ of v^b̄ in the objective; reason: the objective depends on λ only through E[λ | v] (proof, p. 71)
--   - reading: the distribution of the grand-bundle value → an admissible density on [t̲,t̄] with t̲ > 0; reason: the proof applies Proposition 5 to t := v^b̄ (p. 71), which needs the main model (p. 10); v/v^b̄ needs v^b̄ > 0
--   - reading: the value vector → v = t·r with r_∅ = 0, r_b̄ = 1, r ≥ 0, r monotone in b; reason: Section 5.1, pp. 28–29: values monotone in the bundle, v(∅) = 0
--   - encoding: stochastic ratio-monotonicity: (1/v^b̄)v stochastically nondecreasing in v^b̄ → a Markov kernel κ (conditional law of the ratio vector given t) increasing in the usual multivariate stochastic order on [t̲,t̄]; reason: a monotone version of the conditional law
--   - reading: welfare weights λ, λ̃ → Λ and Λ̃ continuous, nonnegative, nonincreasing with E ≤ 1; reason: the main model's redistributive weights with the boundedness E[λ] ≤ 1 (p. 11)
--   - reading: "the optimal mechanism lowers the grand-bundle price in the strong set order" → the sets of prices p ∈ [t̲,t̄] at which pure bundling is optimal satisfy P⋆(Λ̃) ≤ss P⋆(Λ); reason: proof, pp. 71–72: optimal prices p⋆ = F⁻¹(k⋆)
--   - encoding: IC and IR for all types → IC and IR on the closed support of the value distribution; reason: the possible value vectors
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Corollary 3, p. 31

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_31.hex_a6.Def_ScreeningFrontiers_Bundling

open MeasureTheory Set ProbabilityTheory

namespace ScreeningFrontiers

/-- **Corollary 3** (arXiv:2602.20087v2, Corollary 3, p. 31), with the multidimensional model made
explicit. Suppose `v^b̄` is a sufficient statistic for redistribution in that
`E[λ | v] = E[λ | v^b̄]`, which is continuous and nonincreasing in `v^b̄`. Then, under stochastic
ratio-monotonicity: (i) pure bundling is optimal among all stochastic mechanisms; (ii) if the
welfare weights are modified according to the weak majorization order
`∫_z^1 λ(s) ds ≤ ∫_z^1 λ̃(s) ds` for all `z ∈ [0,1]` (with `λ(s) := E[λ | q = s]`, `q` the quantile
of the grand-bundle value), then the optimal grand-bundle price is lower in the strong set order.

Encoding: the grand-bundle value `t = v^b̄` has law `ρ` with an admissible density `f` on
`[t̲, t̄]`, `0 < t̲`; given `t`, the ratio vector `r = v / v^b̄` has law `κ t` (monotone in the bundle,
`r_∅ = 0`, `r_b̄ = 1`), and `v = t·r`; the conditional weight is `Λ(v^b̄)` (`Λ̃` after the
modification), each continuous, nonnegative, nonincreasing with `E ≤ 1`. Mechanisms are IC and IR
on the support of the value distribution. -/
theorem corollary_3 {n : ℕ} (tl th : ℝ) (htl : 0 < tl) (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (κ : Kernel ℝ (BundleValues n)) [IsMarkovKernel κ]
    (hκ : ∀ t ∈ Icc tl th, κ t {r | IsRatioVector r}ᶜ = 0)
    (hSRM : StochRatioMonotone tl th κ)
    (Λ : ℝ → ℝ) (hΛ : IsRedistributive (Icc tl th) (densityMeasure tl th f) Λ) :
    let γ := bundleLaw (densityMeasure tl th f) κ
    let K := γ.support
    (∃ p : ℝ, IsOptimalBundleMech K γ Λ (pureBundling p)) ∧
      ∀ Λ' : ℝ → ℝ, IsRedistributive (Icc tl th) (densityMeasure tl th f) Λ' →
        (∀ z ∈ Icc (0 : ℝ) 1, ∫ s in z..1, Λ (cdfInv tl th f s) ≤ ∫ s in z..1, Λ' (cdfInv tl th f s)) →
          StrongSetLE (optimalBundlePrices tl th K γ Λ') (optimalBundlePrices tl th K γ Λ) := by sorry

end ScreeningFrontiers
