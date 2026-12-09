-- Prove2me | Theorems.hex_26.hex_46.Thm_DupuisDecoupling_Coding_lemma_2_9
-- name    : DupuisDecoupling.Coding.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:06.215476+00:00
-- url     : https://prove2.me/theorems/26468ebd-a7d6-5561-9996-742da06b0d85
-- title:
--   Lemma 2.9: $\mathrm{op}_{B\to C}(M|\psi\rangle)=M\,\mathrm{op}_{B\to A}(|\psi\rangle)$ and $\mathrm{op}_{C\to B}(M|\psi\rangle)=\mathrm{op}_{A\to B}(|\psi\rangle)M_T$
-- statement:
--   For any $|\psi\rangle\in A\otimes B$ and any $M^{A\to C}$,
--   $$\mathrm{op}_{B\to C}(M|\psi\rangle)=M\,\mathrm{op}_{B\to A}(|\psi\rangle),\qquad \mathrm{op}_{C\to B}(M|\psi\rangle)=\mathrm{op}_{A\to B}(|\psi\rangle)M_T,$$
--   where $M|\psi\rangle=(M\otimes\mathbb I^B)|\psi\rangle\in C\otimes B$ and $M_T$ is the transpose of $M$ in the canonical bases. Both identities are stated.
--
--   Differences from the source:
--   - encoding: op_{B→A}(|ψ⟩), op_{B→C}(M|ψ⟩) for vectors of A ⊗ B, C ⊗ B (input the second factor) → op (ψ ∘ Prod.swap), op ((M ⊗ₖ 1) *ᵥ ψ ∘ Prod.swap); reason: op takes the first factor as input; swapping the factors gives op with the second factor as input
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.9, p. 29

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.9,
p. 29 (PDF 41).

"Lemma 2.9. For any |ψ⟩ ∈ A ⊗ B and any M^{A→C}, we have that
op_{B→C}(M|ψ⟩) = M op_{B→A}(|ψ⟩) and op_{C→B}(M|ψ⟩) = op_{A→B}(|ψ⟩) M_T,
where the T subscript denotes transposition."

`M|ψ⟩ = (M ⊗ 𝕀^B)|ψ⟩ ∈ C ⊗ B`. An `op` whose input is the second factor is `op (· ∘ Prod.swap)`;
transposition is in the canonical bases of `A` and `C`.
-/

open Matrix
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- **Lemma 2.9.** Both identities: `op_{B→C}(M|ψ⟩) = M op_{B→A}(ψ)` and
`op_{C→B}(M|ψ⟩) = op_{A→B}(ψ) Mᵀ`. -/
theorem lemma_2_9 {a b c : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (M : Matrix c a ℂ) :
    op (((M ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) ∘ Prod.swap) = M * op (ψ ∘ Prod.swap) ∧
      op ((M ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) = op ψ * Mᵀ := by sorry

end DupuisDecoupling.Coding
