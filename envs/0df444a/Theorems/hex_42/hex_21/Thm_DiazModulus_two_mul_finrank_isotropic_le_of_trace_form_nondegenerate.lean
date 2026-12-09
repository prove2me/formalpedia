-- Prove2me | Theorems.hex_42.hex_21.Thm_DiazModulus_two_mul_finrank_isotropic_le_of_trace_form_nondegenerate
-- name    : DiazModulus.two_mul_finrank_isotropic_le_of_trace_form_nondegenerate
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:37.383899+00:00
-- url     : https://prove2.me/theorems/42216556-b2ae-5d40-aadd-1eada4b5b465
-- title:
--   If (x, y) ↦ ψ₀(xy) is nondegenerate on a finite-dimensional algebra A and ψ₀ vanishes on S², then 2 dim S ≤ dim A
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra, $\psi_0 : A \to k$ a linear form such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$, and $S \subseteq A$ a subspace with $\psi_0(s) = 0$ for every $s \in S^2$ ($S^2$ the span of products of two elements of $S$). Then $2 \dim S \le \dim A$.
-- source:
--   Standard (an isotropic subspace of a nondegenerate symmetric bilinear form has at most half the dimension); Step 3 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- An isotropic subspace of a nondegenerate trace form `(x, y) ↦ ψ₀(xy)` has dimension
`≤ dim A / 2` (Step 3, third bullet). -/
theorem two_mul_finrank_isotropic_le_of_trace_form_nondegenerate {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (S : Submodule k A) (hS : ∀ s ∈ S * S, ψ₀ s = 0) :
    2 * Module.finrank k S ≤ Module.finrank k A := by
  sorry

end DiazModulus
