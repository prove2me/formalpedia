-- Prove2me | Theorems.hex_39.hex_c2.Thm_OptCorrEqEFG_poly_min_norm_zero
-- name    : OptCorrEqEFG.poly_min_norm_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:43:11.257948+00:00
-- url     : https://prove2.me/theorems/39c26b9f-a005-52c0-854f-ff893a3b8913
-- title:
--   A real zero of minimal norm exists
-- statement:
--   Existence of a real zero of minimal norm.
--
--   **Theorem.** Let $Q\in\mathbb Z[X_1,\dots,X_k]$. If the real zero set $Z(Q)=\{x\in\mathbb R^k: Q(x)=0\}$ is nonempty, then it contains a point $x^\ast$ of minimal Euclidean norm:
--   $$
--   \|x^\ast\|^2=\sum_i (x^\ast_i)^2\le\sum_i y_i^2\qquad\text{for every } y\in Z(Q).
--   $$
--
--   The point of $Z(Q)$ closest to the origin is the starting point of the critical-point method of Grigor'ev–Vorobjov and Basu–Roy. Bounding the norm of a point of $Z(Q)$ amounts to bounding $\|x^\ast\|$, which is a critical value of the squared distance function restricted to $Z(Q)$.
-- source:
--   Basu, Pollack, Roy, Algorithms in Real Algebraic Geometry (2nd ed.), Section 13.1 (points of a real algebraic set closest to the origin, used in the proof of Theorem 13.14); Basu and Roy, J. Symbolic Comput. 45 (2010), Section 4

import Mathlib

theorem OptCorrEqEFG.poly_min_norm_zero (k : ℕ) (Q : MvPolynomial (Fin k) ℤ)
    (h : ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0) :
    ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0 ∧
      ∀ y : Fin k → ℝ, MvPolynomial.aeval y Q = 0 → ∑ i, x i ^ 2 ≤ ∑ i, y i ^ 2 := by sorry
