-- Prove2me | Theorems.hex_1a.hex_31.Thm_SparseRatInterp_rational_interpolation_grid_solution
-- name    : SparseRatInterp.rational_interpolation_grid_solution
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:57:58.117066+00:00
-- url     : https://prove2.me/theorems/1a31e854-3a57-5962-b169-e5b2ba74311f
-- title:
--   Bounded-degree rational interpolation on a product grid with undefined responses
-- statement:
--   Let $f,g$ be multivariate polynomials of total degree at most $d$ over a field, with $g$ nonzero. Use a product grid with more than $3d$ distinct values in each coordinate. For every grid point where $g$ is nonzero, impose the homogeneous condition $a(x)=(f(x)/g(x))b(x)$ on a candidate pair of total degree at most $d$ in each component. The input pair is a solution. Every nonzero solution has a nonzero second component and the identity $ag=fb$ holds as a polynomial identity.
-- source:
--   Chuyoon and Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 #569, Lemma 2.5, §2.1. https://eccc.weizmann.ac.il/report/2026/108/. Exact algebraic interpolation constraint lemma.

import Mathlib
open MvPolynomial

namespace SparseRatInterp

theorem rational_interpolation_grid_solution {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g : MvPolynomial σ K) (hg : g ≠ 0) (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    let Valid := fun a b : MvPolynomial σ K => a.totalDegree ≤ d ∧ b.totalDegree ≤ d ∧
      ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b
    Valid f g ∧
      ∀ a b, Valid a b → (a,b) ≠ (0,0) → b ≠ 0 ∧ a * g = f * b := by sorry

end SparseRatInterp
