-- Prove2me | Theorems.hex_2c.hex_14.Thm_MetricTSPSublinear_final_estimate_concentration
-- name    : MetricTSPSublinear.final_estimate_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:01:00.868098+00:00
-- url     : https://prove2.me/theorems/2c145009-78d0-57d2-aa1b-d667eb1c4063
-- title:
--   Final estimate: concentration of the averaged $\widehat Z$
-- statement:
--   The concentration step of the **Final Estimate $\widehat\tau$** paragraph of Section 9.2.2 of Azarmehr–Behnezhad: "We estimate $\mathbb E[Z]$ by averaging $\widetilde O(1/\varepsilon^2)$ independent executions of the two phases. For each execution, we estimate $|N(I)|$ up to an additive error of $\varepsilon U^*/16$ … Averaging the resulting $Z$ for each execution yields an estimate $\widehat Z$ satisfying $|\widehat Z-\mathbb E[Z]|\le\varepsilon U^*/8$ with high probability."
--
--   **Setting.**
--
--   1. $(\Omega,\mathcal F,\mathbb P)$ is a probability space, and $m\ge1$ is the number of executions.
--   2. $Z_1,Z_2,\dots$ are independent random variables, one per execution of the peeling and RGMM phases. Here $Z_i=|N(I)|+2\widehat\mu_H$ with $\widehat\mu_H$ truncated to $[0,U^*/2]$, so $0\le Z_i\le 2U^*$, where $U^*>0$. All $Z_i$ have the same expectation $\mathbb E[Z]$.
--   3. $\widehat Z_i$ is the computed value of the $i$-th execution, where $|N(I)|$ is replaced by its sampling estimate. It satisfies $|\widehat Z_i-Z_i|\le\varepsilon U^*/16$, where $\varepsilon>0$.
--   4. $\widehat Z=\frac1m\sum_{i=1}^m\widehat Z_i$.
--
--   **Claim.**
--   $$\mathbb P\Big[\,|\widehat Z-\mathbb E[Z]|>\frac{\varepsilon U^*}{8}\Big]\le 2\exp\Big(-\frac{m\varepsilon^2}{512}\Big).$$
--
--   In particular $m=512\,\varepsilon^{-2}\ln(2/\delta)=\widetilde O(1/\varepsilon^2)$ executions give failure probability at most $\delta$. This is the "with high probability" in the paper. The bound feeds Claim 9.11 (the estimate $\widehat\tau=\frac\sigma4\max(0,\widehat Z-\varepsilon U^*/4)$).
--
--   **Formalization Note** Executions are indexed by $i\in\{0,\dots,m-1\}$. The deviation bound is for the empirical mean $\frac1m\sum_{i<m}\widehat Z_i$, and the probability is `P.real` of the deviation event.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, paragraph 'Final Estimate', first paragraph of p.41

import Mathlib

namespace MetricTSPSublinear

theorem final_estimate_concentration {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z Zhat : ℕ → Ω → ℝ)
    (Ustar ε EZ : ℝ) (hU : 0 < Ustar) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun Z P) (hmeas : ∀ i, Measurable (Z i))
    (hrange : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 2 * Ustar)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = EZ)
    (hhat : ∀ i ω, |Zhat i ω - Z i ω| ≤ ε * Ustar / 16) :
    P.real {ω | ε * Ustar / 8 < |(∑ i ∈ Finset.range m, Zhat i ω) / m - EZ|}
      ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by sorry

end MetricTSPSublinear
