-- Prove2me | Theorems.hex_0e.hex_94.Thm_QuadraticTorusTorsion_card_quadratic_norm_torsion
-- name    : QuadraticTorusTorsion.card_quadratic_norm_torsion
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T12:54:17.119524+00:00
-- url     : https://prove2.me/theorems/0e946b66-4c1a-5a1d-9aa0-3dddefc9a26a
-- title:
--   Prime-power torsion of a quadratic norm over a finite field
-- statement:
--   Let $K$ be a finite field of odd characteristic and cardinality $q$, let $d\in K^\times$, and put $A=K[u]/(u^2-d)$. On $A$ use the quadratic norm $N(a+bu)=a^2-db^2$. Let $m=q-1$ if $d$ is a square in $K$, and $m=q+1$ otherwise.
--
--   For every prime $\ell$ and every $k\ge0$, the number of elements $z\in A$ with $N(z)=1$ and $z^{\ell^k}=1$ is
--   $$
--   \ell^{\min(k,v_\ell(m))}.
--   $$
--   Here $v_\ell$ is the exponent of $\ell$ in the positive integer $m$. The Lean statement uses $\operatorname{QuadraticAlgebra}(K,d,0)$ for $A$.
-- source:
--   Classical quadratic norm calculation and cyclic-group power kernels. For finite-field norm surjectivity, see Keith Conrad, Finite Fields, Theorem 5.7, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf#page=11.

import Mathlib
open scoped Classical

theorem QuadraticTorusTorsion.card_quadratic_norm_torsion (K : Type*) [Field K] [Fintype K]
    (d : K) (hd : d ≠ 0) (hTwo : (2 : K) ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {z : QuadraticAlgebra K d 0 // z.norm = 1 ∧ z ^ (p ^ k) = 1} =
      p ^ min k ((if IsSquare d then Nat.card K - 1 else Nat.card K + 1).factorization p) := by sorry
