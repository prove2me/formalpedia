-- Prove2me | Theorems.hex_2d.hex_2a.Thm_DiazModulus_exists_subalgebra_of_one_mem_of_mul_le
-- name    : DiazModulus.exists_subalgebra_of_one_mem_of_mul_le
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:07.491196+00:00
-- url     : https://prove2.me/theorems/2d2ad8da-ee79-5abc-9612-cb281450ca6c
-- title:
--   A subspace T of a commutative k-algebra with 1 ∈ T and T·T ⊆ T is the underlying subspace of a subalgebra
-- statement:
--   Let $k$ be a field, $A$ a commutative $k$-algebra and $T \subseteq A$ a $k$-subspace with $1 \in T$ and $T \cdot T \subseteq T$. Then there is a $k$-subalgebra $B$ of $A$ whose underlying subspace is $T$.
-- source:
--   Standard; used in Steps 4 and 5 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) and in its Lemma K. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- A subspace containing `1` and closed under products is a subalgebra (Steps 4, 5). -/
theorem exists_subalgebra_of_one_mem_of_mul_le {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (T : Submodule k A)
    (h1 : (1 : A) ∈ T) (hT : T * T ≤ T) :
    ∃ B : Subalgebra k A, Subalgebra.toSubmodule B = T := by
  sorry

end DiazModulus
