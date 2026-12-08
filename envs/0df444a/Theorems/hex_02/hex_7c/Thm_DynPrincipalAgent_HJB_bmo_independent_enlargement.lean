-- Prove2me | Theorems.hex_02.hex_7c.Thm_DynPrincipalAgent_HJB_bmo_independent_enlargement
-- name    : DynPrincipalAgent.HJB.bmo_independent_enlargement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:06:21.877686+00:00
-- url     : https://prove2.me/theorems/027c34b2-8b2c-5a8c-8415-ecff8bfeb1fd
-- title:
--   Conditional bounds survive an independent enlargement
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and let $\mathcal G,\mathcal H\subseteq\mathcal F$ be independent sub-$\sigma$-algebras. Let $\mathcal F'\subseteq\mathcal H$, let $Y\ge0$ be $\mathcal H$-measurable (with values in $[0,\infty]$), and let $c<\infty$. If
--   $$
--   \mathbb E\big[Y\,\mathbf 1_{A'}\big]\le c\,P(A')\qquad\text{for every }A'\in\mathcal F',
--   $$
--   then
--   $$
--   \mathbb E\big[Y\,\mathbf 1_{A}\big]\le c\,P(A)\qquad\text{for every }A\in\mathcal G\vee\mathcal F'.
--   $$
--
--   Equivalently, $\mathbb E[Y\mid\mathcal F']\le c$ implies $\mathbb E[Y\mid\mathcal G\vee\mathcal F']\le c$: adding independent information does not change the conditional expectation of an $\mathcal H$-measurable variable. In the paper this is how the BMO-type condition (2.1) for a sensitivity $Z$ on the shifted space $[t_1,T]$, which is stated for the filtration $\mathbb F^{t_1}$, transfers to the larger filtration $\mathbb F^{t}$, $t\le t_1$. Here $\mathcal G=\sigma(B_r:r\le t_1)$ and $\mathcal H=\sigma(B_{t_1+u}-B_{t_1}:u\ge0)$.
-- source:
--   Standard independence property of conditional expectations (e.g. Williams, Probability with Martingales, §9.7(k)); used for J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Definition 2.1 (ii), condition (2.1), on the shifted space (p. 11) in the concatenations of Section 4.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem bmo_independent_enlargement {Ω : Type} [mΩ : MeasurableSpace Ω] {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A := by sorry
end DynPrincipalAgent.HJB
