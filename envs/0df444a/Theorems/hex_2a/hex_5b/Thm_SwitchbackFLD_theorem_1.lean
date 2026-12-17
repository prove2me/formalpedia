-- Prove2me | Theorems.hex_2a.hex_5b.Thm_SwitchbackFLD_theorem_1
-- name    : SwitchbackFLD.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:46.357851+00:00
-- url     : https://prove2.me/theorems/2a5b6020-3b44-5e35-92d2-cd7500b9aaae
-- title:
--   Theorem 1 — the naive total-sales two-price estimator converges to (1/q + γ/(1−γ))·d(p*)
-- statement:
--   **Theorem 1 (Bias of Two-Price Experiments).** Consider the two-price design $S=(p^*,p^*-\epsilon)$, $q=(1-q,q)$ with $q\in(0,1)$ and $p^*>0$. Suppose all buyers have the same patience level $\gamma$ and Assumptions 1, 2, 3 and 5 hold. Assume also the model of §3 (unit arrival mass, values in $[0,V]$) and footnote 5. The estimator (16), $\hat d=(C^{(0)}-C^{(1)})/\epsilon$ is multiplicatively biased:
--   $$\lim_{\epsilon\to0}\ \lim_{\delta\to0}\ \mathbb E[\hat d(p^*)]=\Big(\frac1q+\frac{\gamma}{1-\gamma}\Big)\,d(p^*).$$
--   Both limits exist: for all small $\epsilon>0$ the estimator is integrable for small $\delta$ and the inner limit exists.
--
--   Differences from the source:
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - encoding: lim_{ϵ→0} lim_{δ→0} E[d̂(p*)] → one-sided limits ϵ → 0+, δ → 0+, with E[d̂] existing for small δ and the inner limit existing for all small ϵ; reason: ϵ > 0 and δ ∈ (0,1) are the only meaningful values; the existence of both limits is part of the printed equation
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
--   - encoding: Assumption 3's 'ϵ0-neighborhood of p*' → 0 < ϵ0; reason: a neighbourhood has positive radius; with ϵ0 ≤ 0 the clause would be empty, which the printed assumption does not intend
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 1, p. 17

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

open Filter Topology

/-- **Theorem 1** (Bias of Two-Price Experiments) (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments
with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 1, p. 17). Suppose that all buyers have
the same patience level `γ` and Assumptions 1, 2, 3, 5 are satisfied. The estimator
of the demand gradient `d̂(p*)` in Equation (16) is multiplicatively biased, with
`lim_{ϵ→0} lim_{δ→0} E[d̂(p*)] = (1/q + γ/(1 − γ)) · d(p*)`.

**Formalization Note.** Two-price design `S = (p*, p* − ϵ)`, `q = (1 − q, q)` with
`q ∈ (0, 1)` (p. 16). Prices are nonnegative (pp. 10, 13), so `0 < p*` (for `p* = 0` no
design with `ϵ > 0` exists); the upper price bound `p̄` is any constant `≥ p*` and plays no
role. The population is the model of p. 9 (`IsModel V`) with every buyer of patience `γ`;
Assumption 1 is `∃ Γ`, Assumption 3 `∃ ϵ0 > 0, d0, ρ` (a single process); Assumption 5 is
built into the buyers' optimal decisions (post-experiment beliefs arbitrary, possibly
design-dependent); footnote 5 (measurable sales sets) is assumed for every valid design
(nonnegative prices). The iterated limit is stated with both limits: for all small `ϵ > 0` the estimator is integrable for small
`δ` and `lim_{δ→0+} E[d̂]` exists (`lim1 ϵ`), and `lim1 ϵ` tends to the stated value as
`ϵ → 0+`. -/
theorem theorem_1 (V pstar q γ : ℝ) (hp : 0 < pstar) (hq : 0 < q ∧ q < 1) (P : Population)
    (hP : IsModel V P) (hγ : ∀ ω, P.pat ω = γ) (hA1 : ∃ Γ, Assumption1 Γ P)
    (hA2 : Assumption2 P) (hA3 : ∃ ϵ0 d0 ρ : ℝ, 0 < ϵ0 ∧ Assumption3 pstar ϵ0 d0 ρ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ twoS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (twoS pstar ϵ) (twoQ q) δ P) :
    ∃ lim1 : ℝ → ℝ,
      (∀ᶠ ϵ in 𝓝[>] (0 : ℝ),
        (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveTotal pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveTotal pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 (lim1 ϵ))) ∧
      Tendsto lim1 (𝓝[>] 0) (𝓝 ((1 / q + γ / (1 - γ)) * demandGradient P pstar)) := by sorry

end SwitchbackFLD
