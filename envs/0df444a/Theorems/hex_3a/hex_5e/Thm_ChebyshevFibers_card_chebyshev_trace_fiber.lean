-- Prove2me | Theorems.hex_3a.hex_5e.Thm_ChebyshevFibers_card_chebyshev_trace_fiber
-- name    : ChebyshevFibers.card_chebyshev_trace_fiber
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T12:54:15.449356+00:00
-- url     : https://prove2.me/theorems/3a5e4184-0e56-5b4d-a1d8-935f45d8cde4
-- title:
--   Exact Chebyshev fiber count on the trace of a finite cyclic subgroup
-- statement:
--   Let $K$ be a field and let $G$ be a finite cyclic subgroup of $K^\times$ of order $M$. Put $\tau(u)=u+u^{-1}$ and $f(x)=x^2-2$. Fix $z\in G$ with $z\ne z^{-1}$, and write $d=\gcd(M,2^k)$.
--
--   Among the distinct field elements in $\tau(G)$, the number of $x$ with $f^k(x)=\tau(z)$ is
--   $$
--   \begin{cases}
--   d & \text{if }z^{M/d}=1,\\
--   0 & \text{otherwise}.
--   \end{cases}
--   $$
--   Here $f^k$ means $k$-fold iteration. [Mathlib's monic Chebyshev polynomials](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Chebyshev.lean)
-- source:
--   Lean handoff D1 (cyclic trace formulation). Classical monic Chebyshev composition: Mathlib, Polynomial.Chebyshev.C_mul.

import Mathlib
open scoped Classical

theorem ChebyshevFibers.card_chebyshev_trace_fiber {K : Type*} [Field K] (G : Subgroup Kˣ) [Finite G] [IsCyclic G]
    (k : ℕ) (z : G) (hz : z ≠ z⁻¹) :
    let trace : G → K := fun u => (u.val : K) + ((u⁻¹ : G).val : K)
    let step : K → K := fun x => x ^ 2 - 2
    let d := (Nat.card G).gcd (2 ^ k)
    Nat.card {x : K // (∃ u : G, trace u = x) ∧ step^[k] x = trace z} =
      if z ^ (Nat.card G / d) = 1 then d else 0 := by sorry
