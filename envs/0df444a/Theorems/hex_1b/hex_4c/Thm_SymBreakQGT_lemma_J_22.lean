-- Prove2me | Theorems.hex_1b.hex_4c.Thm_SymBreakQGT_lemma_J_22
-- name    : SymBreakQGT.lemma_J_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:00:50.709612+00:00
-- url     : https://prove2.me/theorems/1b4c015b-d59a-5a34-89a9-1f3ddddd90d5
-- title:
--   Lemma J.22 — tensorization of multilinear estimates: ‖T̃‖ ≤ C_T √(Π dim U_i)
-- statement:
--   **Lemma J.22** (tensorization of multilinear estimates; arXiv:2609.11926v3, SM p. 69). Let
--   `U_i = ℂ^{n_i}` (`i = 1, …, r`) be finite-dimensional Hilbert spaces, `E`, `H` Hilbert spaces, and
--   `T : U₁ × ⋯ × U_r × E → H` multilinear with `‖T(u₁, …, u_r, ξ)‖ ≤ C_T (Π ‖u_i‖) ‖ξ‖` (J.125). Then its
--   linear extension `T̃ : U₁ ⊗ ⋯ ⊗ U_r ⊗ E → H` satisfies `‖T̃‖ ≤ C_T √(Π_i dim U_i)`: for every element
--   `Σ_α e_α ⊗ ξ_α` (product basis `e_α`), `‖Σ_α T(e_α, ξ_α)‖ ≤ C_T √(Π n_i) (Σ_α ‖ξ_α‖²)^{1/2}`.
--
--   Differences from the source:
--   - encoding: U_i finite-dimensional Hilbert spaces; linear extension T̃ on U₁ ⊗ ⋯ ⊗ U_r ⊗ E → U_i = ℂ^{n_i}; T̃(Σ_α e_α ⊗ ξ_α) = Σ_α T(e_α, ξ_α) with ‖Σ e_α ⊗ ξ_α‖² = Σ‖ξ_α‖²; reason: every element of U ⊗ E has this form
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.22, SM p. 69 (PDF 79)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.22** (tensorization of multilinear estimates; arXiv:2609.11926v3, SM p. 69). Let
`U_i = ℂ^{n_i}` (`i = 1, …, r`) be finite-dimensional Hilbert spaces, `E`, `H` Hilbert spaces, and
`T : U₁ × ⋯ × U_r × E → H` multilinear with `‖T(u₁, …, u_r, ξ)‖ ≤ C_T (Π ‖u_i‖) ‖ξ‖` (J.125). Then its
linear extension `T̃ : U₁ ⊗ ⋯ ⊗ U_r ⊗ E → H` satisfies `‖T̃‖ ≤ C_T √(Π_i dim U_i)`: for every element
`Σ_α e_α ⊗ ξ_α` (product basis `e_α`), `‖Σ_α T(e_α, ξ_α)‖ ≤ C_T √(Π n_i) (Σ_α ‖ξ_α‖²)^{1/2}`. -/
theorem lemma_J_22 {r : ℕ} (nd : Fin r → ℕ) {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T : MultilinearMap ℂ (fun i : Fin r => EuclideanSpace ℂ (Fin (nd i))) (E →ₗ[ℂ] H)) (CT : ℝ)
    (hT : ∀ (u : ∀ i, EuclideanSpace ℂ (Fin (nd i))) (ξ : E), ‖T u ξ‖ ≤ CT * (∏ i, ‖u i‖) * ‖ξ‖) :
    ∀ ξ : (∀ i, Fin (nd i)) → E,
      ‖∑ α, T (fun i => EuclideanSpace.single (α i) 1) (ξ α)‖ ≤
        CT * Real.sqrt (∏ i, (nd i : ℝ)) * Real.sqrt (∑ α, ‖ξ α‖ ^ 2) := by sorry

end SymBreakQGT
