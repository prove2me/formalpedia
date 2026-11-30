-- Prove2me | Theorems.hex_46.hex_8f.Thm_MetricTSPSublinear_computed_core_exists
-- name    : MetricTSPSublinear.computed_core_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:33:30.598587+00:00
-- url     : https://prove2.me/theorems/468f153a-12a4-5905-a49c-f643b3f32ba3
-- title:
--   Computed core: $K(S)$ is the maximum weight of a dominated Steiner tree, attained by $C$
-- statement:
--   The computed core of Azarmehr–Behnezhad (Section 5.3, also Section 2.2.1): "the algorithm computes an optimal dominated Steiner tree $C$ for the metric induced by the core terminals $S$. That is, it holds that $w(C)=K(S)$."
--
--   **Setting.** $d$ is a metric on $\{0,\dots,n-1\}$, and $S$ is a nonempty set of terminals. A Steiner tree on $S$ is a weighted tree (nonnegative weights) whose node set contains $S$ and whose leaves are terminals. It is dominated if $d_F(u,v)\le d(u,v)$ for all $u,v\in S$. $K(S)$ is the value of the Cut LP on the metric induced by $S$.
--
--   **Claim.**
--
--   1. There is a dominated Steiner tree $C$ on $S$ with $w(C)=K(S)$.
--   2. Every dominated Steiner tree $F$ on $S$ has $w(F)\le K(S)$.
--
--   So $K(S)=\max\{w(F): F\text{ a dominated Steiner tree on }S\}$, and the computed core $C$ is a maximizer.
--
--   **Formalization Note** Steiner trees are the published `SteinerTree S`, domination is `Dominated d F`, and $K(S)$ is `cutLP d S`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.3, the computed core w(C) = K(S) (p.17); Section 2.2.1 (p.6)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_53.hex_a2.Def_MetricTSPSublinear_Dominated

namespace MetricTSPSublinear

theorem computed_core_exists {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (∃ C : SteinerTree S, Dominated d C ∧ C.weight = cutLP d S) ∧
      ∀ F : SteinerTree S, Dominated d F → F.weight ≤ cutLP d S := by sorry

end MetricTSPSublinear
