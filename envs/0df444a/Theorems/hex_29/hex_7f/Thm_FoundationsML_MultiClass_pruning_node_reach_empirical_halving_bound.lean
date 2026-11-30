-- Prove2me | Theorems.hex_29.hex_7f.Thm_FoundationsML_MultiClass_pruning_node_reach_empirical_halving_bound
-- name    : FoundationsML.MultiClass.pruning_node_reach_empirical_halving_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:35.774465+00:00
-- url     : https://prove2.me/theorems/297f4814-2690-5b95-b1f2-c5001da6dcf9
-- title:
--   Nodes with large reach probability are not under-sampled by a factor 2 (Kearns–Mansour 1998, Lemma 4)
-- statement:
--   This is Lemma 4 of Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998).
--
--   Let $S=(Z_1,\dots,Z_m)$, $m\ge1$, be a sample of independent random examples with common distribution $D$ on $\mathcal Z$. Let $V$ be a finite set of $t=|V|$ nodes of a decision tree, and for each node $v$ let $R_v\subseteq\mathcal Z$ be the measurable set of examples reaching $v$. Write
--   $$
--   p_v=D(R_v),\qquad \hat p_v=\frac{m_v}{m},\qquad m_v=\bigl|\{i:Z_i\in R_v\}\bigr|,
--   $$
--   for the reach probability of $v$ and its empirical estimate.
--
--   **Lemma.** For every $\delta\in(0,1]$,
--   $$
--   \Pr_S\Bigl[\exists v\in V:\ p_v>\frac{12\ln(t/\delta)}{m}\ \text{ and }\ p_v\ge2\hat p_v\Bigr]\le\delta .
--   $$
--
--   So with probability at least $1-\delta$, every node whose reach probability exceeds $12\ln(t/\delta)/m$ satisfies $p_v<2\hat p_v$: the empirical reach underestimates the true reach by at most a factor $2$. In the analysis of the bottom-up pruning algorithm this lets the sum $\sum_v\sqrt{r_v/m_v}\,p_v$ over well-reached nodes be bounded in terms of the empirical counts $m_v$ (eq. (21) of the source).
--
--   **Formalization Note** The failure event is not assumed measurable; its outer measure is bounded. The count $m_v$ is written as a sum of indicators.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 5, Lemma 4 and its proof via the relative Chernoff bound and eq. (20), p. 12-13

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem pruning_node_reach_empirical_halving_bound {Ω 𝒵 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (V : Finset ι) (reach : ι → Set 𝒵) (hreach : ∀ v, MeasurableSet (reach v))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | ∃ v ∈ V, 12 * Real.log (V.card / δ) / m < D.real (reach v) ∧
        2 * ((∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (Z i ω)) / m) ≤ D.real (reach v)} ≤
      ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
