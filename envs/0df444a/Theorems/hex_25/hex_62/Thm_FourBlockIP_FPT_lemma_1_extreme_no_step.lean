-- Prove2me | Theorems.hex_25.hex_62.Thm_FourBlockIP_FPT_lemma_1_extreme_no_step
-- name    : FourBlockIP.FPT.lemma_1_extreme_no_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:12:45.771523+00:00
-- url     : https://prove2.me/theorems/2562e836-10f8-5102-a50c-16ea62c99519
-- title:
--   Lemma 1 of KLL: an extreme point of $\operatorname{conv}X^*$ admits no symmetric step inside $X^*$
-- statement:
--   Let $S\subseteq\mathbb R^m$ and let $x$ be an extreme point (vertex) of the convex hull $\operatorname{conv}S$. If $p\in\mathbb R^m$ is such that both $x-p$ and $x+p$ lie in $S$, then
--
--   $$p=0 .$$
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, $S$ is the set of lattice maximisers of $g=f-h$ on $kP$, and Lemma 3 together with midpoint convexity provides a nonzero integer $p$ with $x^*\pm p\in S$ whenever $x^*$ is not a vertex of $kP$. This statement is the resulting contradiction, so $x^*$ must be a vertex of $kP$.
--
--   **Formalization Note** Vertices are Mathlib's `Set.extremePoints ℝ (convexHull ℝ S)`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 6, proof of Lemma 1: 'Let x* be a vertex of the set X* = conv{x ∈ kP ∩ Z^m : g(x) = g*} ... showing that g(x*) = g(x − p) = g(x + p), i.e., x − p, x + p ∈ X*. This contradicts that x* was a vertex of X*.'

import Mathlib

namespace FourBlockIP.FPT

theorem lemma_1_extreme_no_step {m : ℕ} (S : Set (Fin m → ℝ)) (x p : Fin m → ℝ)
    (hx : x ∈ Set.extremePoints ℝ (convexHull ℝ S)) (hm : x - p ∈ S) (hp : x + p ∈ S) :
    p = 0 := by sorry

end FourBlockIP.FPT
