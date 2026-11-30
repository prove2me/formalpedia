-- Prove2me | Theorems.hex_0d.hex_24.Thm_PrescAnalytics_KNN_knn_weight_sum_eq_one
-- name    : PrescAnalytics.KNN.knn_weight_sum_eq_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:54.822191+00:00
-- url     : https://prove2.me/theorems/0d247d3f-cb23-5f06-98a0-67a44a0c0619
-- title:
--   The kNN weights (12) with $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$ sum to one for $N\ge 2$
-- statement:
--   Let $x^0,x^1,\dots$ be points of $\mathbb R^{d_x}$, $x\in\mathbb R^{d_x}$ a query point, $C>0$ and $\delta\in\mathbb R$. For $N\ge 2$ put $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$ and let $w_{N,i}(x)=\frac1{k_N}\mathbb I[x^i$ is one of the $k_N$ nearest neighbours of $x$ among $x^0,\dots,x^{N-1}]$, ties among equidistant points being broken by lower index first. Then
--
--   $$\sum_{i=0}^{N-1} w_{N,i}(x)=1.$$
--
--   The point is that $1\le k_N\le N-1$ and the lexicographic neighbour ranks of $x^0,\dots,x^{N-1}$ are a permutation of $0,\dots,N-1$, so exactly $k_N$ points receive weight $1/k_N$. This normalisation is used to pass from upper bounds on weighted means of $M-h$ to lower bounds on weighted means of $h$.
-- source:
--   Bertsimas–Kallus, From Predictive to Prescriptive Analytics, arXiv:1402.5481v4, p. 10, eq. (12), and p. 19 (choice of k in Theorem 5)

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem knn_weight_sum_eq_one {dx : ℕ} (C δ : ℝ) (hC : 0 < C)
    (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range N, knnWeight C δ xs x N i = 1 := by sorry

end PrescAnalytics.KNN
