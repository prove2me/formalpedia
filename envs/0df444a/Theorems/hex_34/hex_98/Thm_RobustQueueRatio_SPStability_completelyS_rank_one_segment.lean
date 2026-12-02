-- Prove2me | Theorems.hex_34.hex_98.Thm_RobustQueueRatio_SPStability_completelyS_rank_one_segment
-- name    : RobustQueueRatio.SPStability.completelyS_rank_one_segment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:36:52.861774+00:00
-- url     : https://prove2.me/theorems/34986d24-1b48-5df4-a23a-dc8e68d16801
-- title:
--   Completely-$S$ is convex along rank-one segments
-- statement:
--   This is the matrix-theoretic core of Theorem 5(i) (orthogonal convexity of completely-$S$).
--
--   Recall (Definition 4 of the source) that a square matrix is an $S$-matrix if there is $u>0$ with $Ru>0$, and that a $J\times J$ matrix is *completely-$S$* if each of its principal sub-matrices $R_{bb}$, $\emptyset\neq b\subseteq\{1,\dots,J\}$, is an $S$-matrix.
--
--   **Theorem.** Let $A$ be a real $J\times J$ matrix and $d,w\in\mathbb R^J$. If both $A$ and $A+dw^{\top}$ are completely-$S$, then for every $t\in[0,1]$
--   $$
--   A+t\,dw^{\top}\ \text{ is completely-}S .
--   $$
--
--   In other words, the set of completely-$S$ matrices is convex along every rank-one direction. By Theorem 6 of the source, for ratio-matrix neighbors $\Delta_1,\Delta_2$ the reflection matrix of $\Delta_3=\lambda\Delta_1+(1-\lambda)\Delta_2$ is $R_{\Delta_3}=\beta R_{\Delta_1}+(1-\beta)R_{\Delta_2}$ with $\beta\in(0,1)$, and $R_{\Delta_1}-R_{\Delta_2}$ has rank at most one, because $R_{\Delta_1}^{-1}$ and $R_{\Delta_2}^{-1}$ differ in a single column. So this theorem gives the completely-$S$ part of Theorem 5, and hence of the Chen-$S$ statement 5(ii).
--
--   **Formalization Note** `vecMulVec d w` is the outer product $dw^{\top}$. The source proves Theorem 5(i) by an LP-duality argument (pp. 27–28). This lemma isolates the rank-one convexity it needs.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3: Definition 4 (p. 10), Theorem 5(i) (p. 13), Theorem 6 (p. 14), proof of Theorem 5 (pp. 27-28). Rank-one core of Theorem 5(i).

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
open Matrix

namespace RobustQueueRatio.SPStability

/-- Completely-S is preserved along a rank-one segment between two completely-S matrices. -/
theorem completelyS_rank_one_segment {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) (d w : Fin J → ℝ)
    (hA0 : IsCompletelyS A) (hA1 : IsCompletelyS (A + vecMulVec d w)) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsCompletelyS (A + t • vecMulVec d w) := by sorry

end RobustQueueRatio.SPStability
