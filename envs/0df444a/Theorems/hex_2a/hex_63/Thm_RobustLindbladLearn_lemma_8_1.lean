-- Prove2me | Theorems.hex_2a.hex_63.Thm_RobustLindbladLearn_lemma_8_1
-- name    : RobustLindbladLearn.lemma_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:48.662572+00:00
-- url     : https://prove2.me/theorems/2a631abe-1984-5afd-935e-64b1487753d0
-- title:
--   Lemma 8.1 — coefficient restrictions L^can_B are valid, positive on subsets of B, consistent, and have range ≤ r₀ and strength ≤ C_k ᾱ
-- statement:
--   Lemma 8.1 (Local coefficient restrictions), arXiv:2606.23652v2, p. 44. Fix k. There is C_k < ∞ (depending only on k) such that for every n, every local-positive k-local decomposition L = Σ_e L_e (local Hamiltonians H_e, Kossakowski blocks X^e ⪰ 0 given by the jump operators) and every B ⊆ [n]: L^can_B is a valid k-local Lindblad generator, admits a positive decomposition on subsets of B of cardinality at most k, and equals the sum of the restricted terms L^B_e (Hamiltonian coefficients and principal Kossakowski submatrices X^{e,B} supported in B); the restrictions are consistent, (L^can_C)^can_B = L^can_B for B ⊆ C; and if the decomposition is geometrically (k, r₀)-local with weighted strength at most ᾱ, the induced decomposition {L^B_e} (term L^B_e on e ∩ B) has range at most r₀ and weighted interaction strength at most C_k ᾱ.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: local Kossakowski matrices X^e ⪰ 0 and the principal submatrices X^{e,B} → jump coefficients of each term (X^e = Σ_a ℓ_a ℓ_a†) and their restriction to strings supported in B (restrictTD); reason: restricting jump coefficients gives exactly the principal submatrix; same objects
--   - encoding: L^can_B regarded on B or acting trivially on B^c → an n-qubit generator; "positive decomposition on subsets of B" as IsValidOn k B; reason: same generator
--   - encoding: geometrically (k, r₀)-local: diam(e) ≤ r₀ for nonzero terms → a SiteMetric on [n] and GeoLocal; the induced terms L^B_e on e ∩ B; reason: same notions
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 8.1, p. 44

import Mathlib
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 8.1 (Local coefficient restrictions), arXiv:2606.23652v2, p. 44. Fix `k`. There is
`C_k < ∞` (depending only on `k`) such that for every `n`, every local-positive `k`-local
decomposition `L = Σ_e L_e` (local Hamiltonians `H_e`, Kossakowski blocks `X^e ⪰ 0` given by the
jump operators) and every `B ⊆ [n]`: `L^can_B` is a valid `k`-local Lindblad generator, admits a
positive decomposition on subsets of `B` of cardinality at most `k`, and equals the sum of the
restricted terms `L^B_e` (Hamiltonian coefficients and principal Kossakowski submatrices
`X^{e,B}` supported in `B`); the restrictions are consistent, `(L^can_C)^can_B = L^can_B` for
`B ⊆ C`; and if the decomposition is geometrically `(k, r₀)`-local with weighted strength at most
`ᾱ`, the induced decomposition `{L^B_e}` (term `L^B_e` on `e ∩ B`) has range at most `r₀` and
weighted interaction strength at most `C_k ᾱ`. -/
theorem lemma_8_1 (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (n : ℕ) (D : Decomp n) (B : Finset (Fin n)),
      (IsValidK k (canRestrict B (genK k D)) ∧ IsValidOn k B (canRestrict B (genK k D)) ∧
        genK k (fun e => restrictTD B (D e)) = canRestrict B (genK k D)) ∧
      (∀ B' : Finset (Fin n), B ⊆ B' →
        canRestrict B (canRestrict B' (genK k D)) = canRestrict B (genK k D)) ∧
      ∀ (μ : SiteMetric n) (r0 abar : ℝ), GeoLocal μ k r0 D → alphaD k D ≤ abar →
        (∀ e ∈ regions n k, termSuper e (restrictTD B (D e)) ≠ 0 → DiamLE μ (e ∩ B) r0) ∧
        ∀ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e ∩ B),
          norm22 (adjHS (termSuper e (restrictTD B (D e)))) ≤ Ck * abar := by sorry

end RobustLindbladLearn
