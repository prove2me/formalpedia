-- Prove2me | Theorems.hex_32.hex_62.Thm_BipartiteQS_Semigroup_lemma_2_1
-- name    : BipartiteQS.Semigroup.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:02.747382+00:00
-- url     : https://prove2.me/theorems/3262f5a6-af24-568f-b34f-8fd7fbb5acef
-- title:
--   Lemma 2.1 — $\mathrm{hom}(V,W)\cong V^\star\otimes W$ via $A\mapsto\sum_i\langle e_i|\otimes A|e_i\rangle$
-- statement:
--   Let $V$ and $W$ be finite-dimensional complex vector spaces and let $|e_i\rangle$ be a basis of $V$ with dual functionals $\langle e_i|$. Then the map $A\mapsto[\mathbb 1\otimes A]|\psi\rangle=\sum_i\langle e_i|\otimes A|e_i\rangle$ is a linear isomorphism $\hom(V,W)\cong V^\star\otimes W$.
--
--   Differences from the source:
--   - reading: hom(V, W) ≅ V⋆ ⊗ W → the map A ↦ ∑ᵢ ⟨eᵢ| ⊗ A|eᵢ⟩ of the proof is a linear isomorphism; reason: the proof (p. 33) gives this map as the isomorphism, and Corollary 2.5 uses this specific map; a bare isomorphism would only compare dimensions
--   - generalization: orthonormal bases |eᵢ⟩ (proof) → any basis b of V, with ⟨eᵢ| the dual basis functional b.coord i; reason: for an orthonormal basis ⟨eᵢ| is the dual functional, so the statement specializes to the proof's bases
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 2.1, p. 33

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

namespace BipartiteQS.Semigroup

open scoped TensorProduct

/-- **Lemma 2.1** (p. 33). For finite-dimensional complex vector spaces `V` and `W`,
`hom(V, W) ≅ V⋆ ⊗ W`, by the map `A ↦ [𝟙 ⊗ A] |ψ⟩ = ∑ᵢ ⟨eᵢ| ⊗ A|eᵢ⟩` of the proof, for any basis
`|eᵢ⟩` of `V`. -/
theorem lemma_2_1 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (Module.Dual ℂ V ⊗[ℂ] W), ∀ A : V →ₗ[ℂ] W, e A = homToTensor b A := by sorry

end BipartiteQS.Semigroup
