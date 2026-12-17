-- Prove2me | Theorems.hex_44.hex_0e.Thm_SwitchbackFLD_lemma_4
-- name    : SwitchbackFLD.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:32.132962+00:00
-- url     : https://prove2.me/theorems/440e4f3d-0c5d-53a3-b858-5ee131d767df
-- title:
--   Lemma 4 — for a weighted cohort of one patience level, the reconstructions (20) match the expected same-day sales as δ → 0
-- statement:
--   **Lemma 4.** Take the three-price design with fixed $q_i>0$, $\sum_iq_i=1$, $p^*>0$. Let the population be a weighted cohort:
--   - every buyer has the same patience $\gamma\in[0,\Gamma)$, $\Gamma<1$;
--   - values lie in $[0,V]$;
--   - the period-$t$ arrival mass is at most $H$;
--   - the weighted demand $A_t(p)=\mu\{t(\omega)=t,\,v(\omega)\ge p\}$ is twice differentiable on $I=(p^*-\epsilon_0,p^*+\epsilon_0)$ with $|A_t'(p^*)|\le Hd_0$ and $|A_t''|\le H\rho$ on $I$;
--   - its time averages converge to a twice differentiable $D_\gamma$, with averaged derivatives converging to $D_\gamma'$ on $I$;
--   - footnote 5 holds.
--
--   Then for each sufficiently small fixed $\epsilon>0$,
--   $$\lim_{\delta\to0}\big|\mathbb E[\hat N^{(i)}]-\mathbb E[N^{(i)}]\big|=0,\qquad i\in\{0,1,2\}.$$
--   The homogeneous-patience, unit-mass case under the assumptions of Theorem 4 is such a cohort. There $\nu$ has an atom at $\gamma$, so $\mu_t(\gamma)=1/\nu\{\gamma\}\in[1,H]$ and $D_{t|\gamma}=D_t$. The lemma's first sentence is therefore a special case.
--
--   Differences from the source:
--   - reading: two sentences: homogeneous patience under the assumptions of Theorem 4; and "weighted cohorts whose arrival density is bounded by H and whose weighted demand satisfies the corresponding time-average and derivative conditions" → one statement for weighted cohorts (single patience γ, arrival masses ≤ H, |A_t′(p*)| ≤ H d0, |A_t″| ≤ Hρ on I, Cesàro limits (8)–(9)), which contains the homogeneous unit-mass case; reason: the second sentence is stated loosely; this is the version the proof proves (pp. 40–42: N_{t,γ}, C_{t,γ}, the bounds of p. 40), and the first sentence is its special case µ_t = 1/ν{γ}
--   - reading: "asymptotically unbiased for expected same-day sales" → for each sufficiently small fixed ϵ > 0 (∃ ϵ̄ > 0, ∀ ϵ ∈ (0, ϵ̄)), lim_{δ→0} |E[N̂^(i)] − E[N^(i)]| = 0 for i = 0, 1, 2; reason: the notion of Proposition 1, which the lemma supports; the proof needs the thresholds y_i in I, i.e. ϵ small
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Lemma 4, p. 41 (proof pp. 41–42)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

open Filter Topology

/-- **Lemma 4** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Lemma 4, p. 41). Under the assumptions of
Theorem 4, the estimators in Equation (20) are asymptotically unbiased for expected same-day
sales when all buyers have the same patience level `γ`. The argument also applies to weighted
cohorts whose arrival density is bounded by `H` and whose weighted demand satisfies the
corresponding time-average and derivative conditions.

**Formalization Note.** Stated for weighted cohorts (`IsWeightedCohort`, the version the proof
proves, pp. 41–42): one patience level `γ ∈ [0, Γ)`, `Γ < 1`, period arrival masses `µ_t ≤ H`,
weighted demand `A_t(p) = μ{t(ω) = t, v(ω) ≥ p}` twice differentiable on
`I = (p* − ϵ0, p* + ϵ0)` with `|A_t′(p*)| ≤ H d0`, `|A_t″| ≤ Hρ` (the bounds of p. 40), and the
time-average limits (8)–(9) with `D_γ` twice differentiable; footnote 5 for every valid design.
The homogeneous-patience, unit-mass case under the assumptions of Theorem 4 is a weighted cohort
(`ν` has an atom at `γ`, so `γ ∈ E`, `µ_t(γ) = 1/ν{γ} ∈ [1, H]` and `D_{t|γ} = D_t`), so the
first sentence is a special case. "Asymptotically unbiased for expected same-day sales" is read
as in Proposition 1: for each sufficiently small fixed `ϵ > 0`,
`lim_{δ→0} |E[N̂^(i)] − E[N^(i)]| = 0`, `i ∈ {0,1,2}`. -/
theorem lemma_4 (V Γ H d0 ρ ϵ0 pstar γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) (P : Population)
    (hP : IsWeightedCohort V Γ H d0 ρ ϵ0 pstar γ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ threeS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (threeS pstar ϵ) q δ P) :
    ∃ ϵbar > (0 : ℝ), ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar → ∀ i : Fin 3,
      Tendsto (fun δ => |swExp q δ (fun T ι => Nhat pstar q P ϵ δ T ι i) -
          swExp q δ (fun T ι => Nagg (threeS pstar ϵ) q δ P T ι i)|) (𝓝[>] 0) (𝓝 0) := by sorry

end SwitchbackFLD
