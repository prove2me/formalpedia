-- Prove2me | Theorems.hex_2e.hex_7f.Thm_DiazModulus_finrank_multiplier_add_one_of_finrank_sq_eq_succ
-- name    : DiazModulus.finrank_multiplier_add_one_of_finrank_sq_eq_succ
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:23.373522+00:00
-- url     : https://prove2.me/theorems/2e7f0ae0-12d5-576b-898b-d1ffcfb90631
-- title:
--   Lemma K, core: if 1 ∈ S, dim S² = dim S + 1 and S³ ≠ S² in a finite-dimensional algebra, the multipliers {x ∈ S : xS ⊆ S} form a hyperplane of S
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra and $S \subseteq A$ a subspace with $1 \in S$, $\dim S^2 = \dim S + 1$ and $S^3 \ne S^2$ (products of subspaces are spans of products). Let $M = \{x \in S : xt \in S \text{ for all } t \in S\}$. Then $\dim M + 1 = \dim S$.
-- source:
--   Lemma K of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026): the product S/k × S/k → S²/S has rank one, by associativity in degree three. The graded ring of the note is replaced by explicit quotients. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Lemma K, core (rank-one `b`): if `1 ∈ S`, `dim S² = dim S + 1`, `S³ ≠ S²`, then the multiplier
space `{x ∈ S : xS ⊆ S}` is a hyperplane of `S`. -/
theorem finrank_multiplier_add_one_of_finrank_sq_eq_succ {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (S : Submodule k A) (h1 : (1 : A) ∈ S)
    (h2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1) (h3 : S * S * S ≠ S * S)
    (M : Submodule k A) (hM : ∀ x : A, x ∈ M ↔ x ∈ S ∧ ∀ t ∈ S, x * t ∈ S) :
    Module.finrank k M + 1 = Module.finrank k S := by
  sorry

end DiazModulus
