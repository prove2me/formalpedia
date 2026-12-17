-- Prove2me | Theorems.hex_1f.hex_1a.Thm_SwitchbackFLD_proposition_1
-- name    : SwitchbackFLD.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:32.005631+00:00
-- url     : https://prove2.me/theorems/1f1a2833-21e9-576b-b7b4-8aba05bab1dd
-- title:
--   Proposition 1 — the total-sales reconstructions (20) match the expected same-day sales as δ → 0
-- statement:
--   **Proposition 1.** Assume the setting of Theorem 4: the three-price design with fixed $q_i>0$, $\sum_iq_i=1$, $p^*>0$, and a process satisfying Assumptions 1–5 (and footnote 5). Then for each sufficiently small fixed $\epsilon>0$ (there is $\bar\epsilon>0$ such that this holds for all $\epsilon\in(0,\bar\epsilon)$), the estimators (20) are asymptotically unbiased for the expected purchase masses of same-day buyers:
--   $$\lim_{\delta\to0}\big|\mathbb E[\hat N^{(i)}]-\mathbb E[N^{(i)}]\big|=0,\qquad i\in\{0,1,2\}.$$
--   Both expectations exist, since the aggregates are bounded.
--
--   Differences from the source:
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Proposition 1, p. 19 (proof p. 42)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

open Filter Topology

/-- **Proposition 1** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Proposition 1, p. 19). Under the assumptions of
Theorem 4, for each sufficiently small fixed `ϵ > 0`, the estimators in Equation (20) are
asymptotically unbiased for the expected purchase masses `E[N^(i)]` of same-day buyers, i.e.,
`lim_{δ→0} |E[N̂^(i)] − E[N^(i)]| = 0`, `i ∈ {0, 1, 2}`.

**Formalization Note.** Three-price design with fixed `q_i > 0`, `Σ q_i = 1`, `0 < p*`. The
process satisfies the assumptions of Theorem 4 (`InClass`). "Sufficiently small" is per process:
`∃ ϵ̄ > 0, ∀ ϵ ∈ (0, ϵ̄)`. The claim is the limit of the absolute difference, not the existence
of either limit. `E` is `swExp`; the integrands are bounded (`N^(i) ≤ 1/q_i`, `N̂^(i)` bounded
since each buyer buys at most once), so both expectations exist. -/
theorem proposition_1 (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) (P : Population)
    (hP : InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P) :
    ∃ ϵbar > (0 : ℝ), ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar → ∀ i : Fin 3,
      Tendsto (fun δ => |swExp q δ (fun T ι => Nhat pstar q P ϵ δ T ι i) -
          swExp q δ (fun T ι => Nagg (threeS pstar ϵ) q δ P T ι i)|) (𝓝[>] 0) (𝓝 0) := by sorry

end SwitchbackFLD
