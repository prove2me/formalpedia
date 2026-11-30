-- Prove2me | Theorems.hex_3b.hex_1d.Thm_MetricTSPSublinear_cutLP_family_dual_lb
-- name    : MetricTSPSublinear.cutLP_family_dual_lb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:12.274373+00:00
-- url     : https://prove2.me/theorems/3b1d2527-e406-503d-a7f3-3f0940fff671
-- title:
--   Cut-family packing: $\sum_{A_i\text{ sep } u,v}\lambda_i\le d(u,v)\Rightarrow\sum_i\lambda_i\le K(S)$
-- statement:
--   A packing lower bound for the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad by an arbitrary weighted family of cuts (Section 2.1.1, LP (P) and its dual; Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It is the weak-duality inequality for (P), stated for a family of cuts that may repeat.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. Let $A_1,\dots,A_m$ be proper nonempty subsets of $S$ (repetitions allowed), with weights $\lambda_1,\dots,\lambda_m\ge0$. Suppose every pair is "paid for" by its distance:
--   $$\sum_{i:\ A_i\text{ separates }u,v}\lambda_i\;\le\;d(u,v)\qquad\text{for all distinct }u,v\in S,$$
--   where $A_i$ separates $u,v$ if exactly one of them lies in $A_i$.
--
--   **Claim.**
--   $$\sum_{i=1}^m\lambda_i\;\le\;K(S).$$
--
--   Taking the $A_i$ to be singletons gives the vertex-packing bound (`cutLP_vertex_dual_lb`). Taking clusters gives the moat bound (`cutLP_cluster_lb`). For a metric that is a nonnegative combination of cut metrics (an $\ell_1$-embeddable metric) with only proper cuts, it shows that $K(S)$ is at least the total cut weight.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) and dual (D) (p.2-3); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_family_dual_lb {n m : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (A : Fin m → Finset (Fin n)) (lam : Fin m → ℝ)
    (hA : ∀ i, A i ⊆ S ∧ (A i).Nonempty ∧ A i ≠ S) (hlam : ∀ i, 0 ≤ lam i)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∑ i ∈ Finset.univ.filter (fun i => u ∈ A i ∧ v ∉ A i ∨ v ∈ A i ∧ u ∉ A i), lam i ≤ d u v) :
    ∑ i, lam i ≤ cutLP d S := by sorry

end MetricTSPSublinear
