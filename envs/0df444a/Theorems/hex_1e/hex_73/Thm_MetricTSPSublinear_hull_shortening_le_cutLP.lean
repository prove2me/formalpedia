-- Prove2me | Theorems.hex_1e.hex_73.Thm_MetricTSPSublinear_hull_shortening_le_cutLP
-- name    : MetricTSPSublinear.hull_shortening_le_cutLP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:57:14.284028+00:00
-- url     : https://prove2.me/theorems/1e73098e-8a6d-56b5-b3c3-39da4599a79c
-- title:
--   Lemma 4.4: $K(S)\ge w(T_0\langle S\rangle)$ for a dominated shortening
-- statement:
--   The lower-bound step in the proof of **Lemma 4.4** of Azarmehr–Behnezhad ($w(T\langle S\rangle)-2D\le K(S)$): "Since $T_0$ is dominated by the metric, $T_0\langle S\rangle$ is dominated by the metric induced on $S$. That is, $T_0\langle S\rangle$ is a feasible dual solution for the metric induced on $S$. Therefore, we have $K(S)\ge w(T_0\langle S\rangle)$."
--
--   **Setting.**
--
--   1. $d$ is a metric on $\{0,\dots,n-1\}$, and $S$ is a vertex set. $K(S)$ is the value of the Cut LP on the metric induced by $S$.
--   2. $E$ is an edge set (the MST $T$), and $w'\ge0$ are weights on $E$ (the shortening $T_0$). For vertices $u,v$, $d_{T'}(u,v)$ is the $w'$-weight of the edges of $E$ separating $u$ from $v$.
--   3. Domination on $S$: $d_{T'}(u,v)\le d(u,v)$ for all $u,v\in S$.
--   4. $T\langle S\rangle$ is the hull of $S$: the edges of $E$ that separate two points of $S$.
--
--   **Claim.**
--   $$w'(T\langle S\rangle)=\sum_{e\in T\langle S\rangle}w'(e)\;\le\;K(S).$$
--
--   With $w'=w_{T_0}$ and Lemma 4.3, this gives $K(S)\ge w(T_0\langle S\rangle)\ge w(T\langle S\rangle)-2D$.
--
--   **Formalization Note** Neither acyclicity nor spanning is needed, because every hull edge separates two terminals by definition. The hull is the published `hull E S`, and the dual is `IsDualFeasible`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 4.2, proof of Lemma 4.4, lower bound (p.14)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull

namespace MetricTSPSublinear

theorem hull_shortening_le_cutLP {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (w' : Sym2 (Fin n) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w' e) (S : Finset (Fin n))
    (hdom : ∀ u ∈ S, ∀ v ∈ S, treeDist E w' u v ≤ d u v) :
    ∑ e ∈ hull E S, w' e ≤ cutLP d S := by sorry

end MetricTSPSublinear
