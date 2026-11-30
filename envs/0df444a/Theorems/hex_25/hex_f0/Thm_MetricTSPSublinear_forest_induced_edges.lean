-- Prove2me | Theorems.hex_25.hex_f0.Thm_MetricTSPSublinear_forest_induced_edges
-- name    : MetricTSPSublinear.forest_induced_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:32.421484+00:00
-- url     : https://prove2.me/theorems/25f0482b-e9ce-57f6-b045-6b76a997dc34
-- title:
--   Claim 9.12: a forest has at most $|A|-1$ edges inside a nonempty set $A$
-- statement:
--   The forest bound in the proof of **Claim 9.12** of Azarmehr–Behnezhad: "$w(C)=\sum_Ay_A\big(|A|-|R[A]|\big)\ge\sum_Ay_A$, where the last inequality holds since $|R[A]|\le|A|-1$." Here $R$ is the maximum spanning tree and $R[A]$ the set of its edges with both endpoints in the cut $A$.
--
--   **Setting.** $V$ is a finite vertex set, $R$ is an acyclic simple graph on $V$ (a forest, for example a spanning tree), and $A\subseteq V$ is nonempty. Write $R[A]$ for the set of edges of $R$ with both endpoints in $A$.
--
--   **Claim.**
--   $$|R[A]|+1\le|A| .$$
--
--   This is the hypothesis `hforest` of the published `claim_9_12_loads`, which turns the load identities of Claim 9.12 into the bound $w(C)\ge\sum_Ay_A$.
--
--   **Formalization Note** $R[A]$ is the filter of `R.edgeFinset` by "every endpoint lies in $A$".
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4, proof of Claim 9.12, last display (p.44)

import Mathlib

namespace MetricTSPSublinear

theorem forest_induced_edges {V : Type} [Fintype V] [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    (hR : R.IsAcyclic) (A : Finset V) (hA : A.Nonempty) :
    (R.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).card + 1 ≤ A.card := by sorry

end MetricTSPSublinear
