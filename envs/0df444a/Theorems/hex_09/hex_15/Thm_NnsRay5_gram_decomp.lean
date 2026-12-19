-- Prove2me | Theorems.hex_09.hex_15.Thm_NnsRay5_gram_decomp
-- name    : NnsRay5.gram_decomp
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T08:52:38.68851+00:00
-- url     : https://prove2.me/theorems/09150e99-f437-5c47-9594-6242773ef3b9
-- title:
--   Rank-two Gram decomposition of a symmetric real 5x5 matrix with spectrum (3+t,3,-2,-2,-2)
-- statement:
--   Let $t\ge 0$ and let $A$ be a real symmetric $5\times5$ matrix with characteristic polynomial $(X-(3+t))(X-3)(X+2)^3$. Then $A+2I=aa^{T}+cc^{T}$ for vectors $a,c\in\mathbb R^5$ with $\|a\|^2=5+t$, $\|c\|^2=5$, $a\perp c$ (spectral theorem: $A+2I$ is positive semidefinite of rank 2 with eigenvalues $5+t,5$).
-- source:
--   child lemma of AirrW2NonnegSpectra.sym_ray_threshold_ge_one

import Mathlib
open Matrix Polynomial

theorem NnsRay5.gram_decomp (t : ℝ) (ht : 0 ≤ t) (A : Matrix (Fin 5) (Fin 5) ℝ) (hsym : Aᵀ = A)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C (3 + t)) * (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-2)) ^ 3) :
    ∃ a c : Fin 5 → ℝ, (∑ i, a i ^ 2 = 5 + t) ∧ (∑ i, c i ^ 2 = 5) ∧ (∑ i, a i * c i = 0) ∧
      ∀ i j, A i j + (if i = j then 2 else 0) = a i * a j + c i * c j := by sorry
