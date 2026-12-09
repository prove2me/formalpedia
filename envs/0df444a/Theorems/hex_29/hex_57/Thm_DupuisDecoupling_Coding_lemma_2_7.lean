-- Prove2me | Theorems.hex_29.hex_57.Thm_DupuisDecoupling_Coding_lemma_2_7
-- name    : DupuisDecoupling.Coding.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:02.46047+00:00
-- url     : https://prove2.me/theorems/295778fe-e0b5-544f-8cca-7f3b1f28f177
-- title:
--   Lemma 2.7: $\mathrm{op}_{A\to B}(|\psi\rangle^{AB})|\phi\rangle^{AC}=\mathrm{op}_{A\to C}(|\phi\rangle^{AC})|\psi\rangle^{AB}$
-- statement:
--   For any vectors $|\psi\rangle^{AB}\in A\otimes B$ and $|\phi\rangle^{AC}\in A\otimes C$,
--   $$\mathrm{op}_{A\to B}(|\psi\rangle^{AB})|\phi\rangle^{AC}=\mathrm{op}_{A\to C}(|\phi\rangle^{AC})|\psi\rangle^{AB},$$
--   both sides being vectors of $B\otimes C$ (each operator acts on the $A$ factor, with the identity on the other factor).
--
--   Differences from the source:
--   - encoding: the two sides as vectors of B ⊗ C, with implicit identities → (op ψ ⊗ₖ 1_C) *ᵥ ϕ indexed by b × c, compared with (op ϕ ⊗ₖ 1_B) *ᵥ ψ (indexed by c × b) at the swapped index; reason: the thesis identifies B ⊗ C and C ⊗ B through the system labels; the swap is that identification
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.7, p. 27

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.7,
p. 27 (PDF 39).

"Lemma 2.7. Let |ψ⟩^{AB} and |ϕ⟩^{AC} be any vectors in A⊗B and A⊗C respectively. Then,
op_{A→B}(|ψ⟩^{AB})|ϕ⟩^{AC} = op_{A→C}(|ϕ⟩^{AC})|ψ⟩^{AB}."

The left side is `(op_{A→B}(ψ) ⊗ 𝕀^C)|ϕ⟩ ∈ B ⊗ C`, the right side `(op_{A→C}(ϕ) ⊗ 𝕀^B)|ψ⟩ ∈ C ⊗ B`
(implicit identities, p. 7); they are compared as vectors of `B ⊗ C`.
-/

open Matrix
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- **Lemma 2.7.** `op_{A→B}(ψ)|ϕ⟩^{AC} = op_{A→C}(ϕ)|ψ⟩^{AB}` as vectors of `B ⊗ C`. -/
theorem lemma_2_7 {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
    [DecidableEq c] (ψ : a × b → ℂ) (ϕ : a × c → ℂ) :
    ((op ψ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ ϕ) =
      fun p : b × c => ((op ϕ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) (p.2, p.1) := by sorry

end DupuisDecoupling.Coding
