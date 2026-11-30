-- Prove2me | Theorems.hex_19.hex_1c.Thm_PrescAnalytics_KNN_blkBad_summable_ae
-- name    : PrescAnalytics.KNN.blkBad_summable_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:21.647357+00:00
-- url     : https://prove2.me/theorems/191c903f-8e84-5fc2-a02d-a9cb8a4a2973
-- title:
--   For $\mu_X$-a.e. $x$ the Chebyshev bounds of the Etemadi blocks are summable
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^{d_x}\times\mathbb R^{d_y}$ with first marginal $\mu_X$, $g\ge0$ measurable with $E g(Y)<\infty$, and $C>0$, $0<\delta<1$, $\alpha>1$, $\varepsilon>0$. With the Etemadi blocks $n_j$, the sizes $K_j$ and the lexicographic block thresholds $(r_j(x),t_j(x))$ at mass level $p_j=(1+\varepsilon)K_j/n_j$ (see the definition file), let
--   $$b_j(x)=\sum_{i<n_{j+1}}E\Big[\Big(\mathbb I[g(Y)>K_j]+\frac{g(Y)^2\,\mathbb I[g(Y)\le K_j]}{(\varepsilon K_j)^2}\Big)\mathbb I\big[(\|X-x\|,i)\ \text{below}\ (r_j(x),t_j(x))\big]\Big].$$
--   Then for $\mu_X$-a.e. $x$,
--   $$\sum_j b_j(x)<\infty .$$
--
--   The proof integrates over $x$: by the covering lemma a fixed sample point lies below the block threshold of a set of query points of $\mu_X$-mass $O(p_j)$, so $\int b_j\,d\mu_X=O\big(K_j P(g(Y)>K_j)+E[g(Y)^2\mathbb I[g(Y)\le K_j]]/K_j\big)$, which is summable when $E g(Y)<\infty$ because $K_j$ grows geometrically.
-- source:
--   Walk (2010), Theorem 5, p. 24 (covering lemma for nearest neighbours + Etemadi truncation); Walk, J. Multivariate Anal. 99 (2008)

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem blkBad_summable_ae {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), Summable (fun j => blkBad μ g C δ α ε x j) := by sorry

end PrescAnalytics.KNN
