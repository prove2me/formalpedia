-- Prove2me | Theorems.hex_37.hex_1b.Thm_DiazModulus_exists_algHom_of_mul_sub_smul_mem
-- name    : DiazModulus.exists_algHom_of_mul_sub_smul_mem
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:39.051662+00:00
-- url     : https://prove2.me/theorems/371bf6d5-d838-56cd-9016-78658de14d21
-- title:
--   If a ∉ M and xa ∈ ka + M for every x in a subalgebra M, then xa − ε(x)a ∈ M for a k-algebra homomorphism ε : M → k
-- statement:
--   Let $k$ be a field, $A$ a commutative $k$-algebra, $M \subseteq A$ a $k$-subalgebra and $a \in A \setminus M$. Suppose that for every $x \in M$ there is $c \in k$ with $xa - ca \in M$. Then there is a $k$-algebra homomorphism $\varepsilon : M \to k$ with $xa - \varepsilon(x) a \in M$ for every $x \in M$.
-- source:
--   Lemma K of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) (the character ε). Routine. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Lemma K: `xa = ε(x)a + δ(x)` with `δ(x) ∈ S₀` defines a character `ε` of `S₀`. -/
theorem exists_algHom_of_mul_sub_smul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (M : Subalgebra k A) (a : A)
    (ha : a ∉ M) (hMa : ∀ x ∈ M, ∃ c : k, x * a - c • a ∈ M) :
    ∃ ε : M →ₐ[k] k, ∀ x : M, (x : A) * a - ε x • a ∈ M := by
  sorry

end DiazModulus
