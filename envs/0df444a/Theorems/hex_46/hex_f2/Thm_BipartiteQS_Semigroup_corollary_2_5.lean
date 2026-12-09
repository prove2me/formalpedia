-- Prove2me | Theorems.hex_46.hex_f2.Thm_BipartiteQS_Semigroup_corollary_2_5
-- name    : BipartiteQS.Semigroup.corollary_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:06.250582+00:00
-- url     : https://prove2.me/theorems/46f23080-b856-5c76-9f3c-b3347142b42b
-- title:
--   Corollary 2.5 — $\mathrm{hom}_G(V,W)\cong(V^\star\otimes W)^G$ via the map of Lemma 2.1
-- statement:
--   Let $V$ and $W$ be finite-dimensional representations of a group $G$ and $|e_i\rangle$ a basis of $V$. The map $A\mapsto[\mathbb 1\otimes A]|\psi\rangle=\sum_i\langle e_i|\otimes A|e_i\rangle$ restricts to a linear isomorphism $\hom_G(V,W)\cong(V^\star\otimes W)^G$.
--
--   Differences from the source:
--   - reading: hom_G(V, W) ≅ (V⋆ ⊗ W)^G → the map A ↦ ∑ᵢ ⟨eᵢ| ⊗ A|eᵢ⟩ restricts to a linear isomorphism hom_G(V, W) ≃ (V⋆ ⊗ W)^G; reason: the proof (p. 35) states that this map from Lemma 2.1 defines the isomorphism
--   - generalization: orthonormal bases (proof of Lemma 2.1) → any basis of V; reason: specializes to orthonormal bases
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.5, p. 34

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

namespace BipartiteQS.Semigroup

open scoped TensorProduct

/-- **Corollary 2.5** (p. 34). For representations `V`, `W` of `G`,
`hom_G(V, W) ≅ (V⋆ ⊗ W)^G`, by the map `A ↦ [𝟙 ⊗ A] |ψ⟩` of Lemma 2.1 (proof, p. 35): it
restricts to a linear isomorphism from `hom_G(V, W)` onto the invariants of `V⋆ ⊗ W`. -/
theorem corollary_2_5 {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ e : homG ρ σ ≃ₗ[ℂ] (ρ.dual.tprod σ).invariants,
      ∀ A : homG ρ σ, (e A : Module.Dual ℂ V ⊗[ℂ] W) = homToTensor b (A : V →ₗ[ℂ] W) := by sorry

end BipartiteQS.Semigroup
