-- Prove2me | Theorems.hex_0e.hex_cd.Thm_FurrerMinMax_lemma_8
-- name    : FurrerMinMax.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:23.623486+00:00
-- url     : https://prove2.me/theorems/0ecd88b8-014d-53b3-94a2-8e46c8a59540
-- title:
--   Lemma 8: reduction of $\Lambda(\tilde\rho|\tilde\sigma)$ and $\Lambda(\tilde\rho|B)$ to the supports (B1), (B2)
-- statement:
--   Let $P_A,P_B$ be projectors onto closed subspaces $U_A\subseteq H_A$, $U_B\subseteq H_B$ of separable Hilbert spaces, $\tilde\rho_{AB}\in\tau_1^+(H_A\otimes H_B)$ and $\tilde\sigma_B\in\tau_1^+(H_B)$.
--
--   (i) If $(P_A\otimes\mathrm{id}_B)\tilde\rho_{AB}(P_A\otimes\mathrm{id}_B)=\tilde\rho_{AB}$, then $\Lambda(\tilde\rho_{AB}|\tilde\sigma_B)=\inf\{\lambda\in\mathbb R\mid\lambda P_A\otimes\tilde\sigma_B\ge\tilde\rho_{AB}\}$ (B1).
--
--   (ii) If $(\mathrm{id}_A\otimes P_B)\tilde\rho_{AB}(\mathrm{id}_A\otimes P_B)=\tilde\rho_{AB}$, then $\Lambda(\tilde\rho_{AB}|B)=\Lambda(\tilde\rho_{AB}|U_B)$ (B2), the infimum (6) taken over $\tau_1^+(U_B)$ only.
--
--   Values in $[0,\infty]$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: Λ(ρ|σ) = inf{λ ∈ ℝ | λ id_A ⊗ σ ≥ ρ} → infimum of max(λ, 0) in [0, ∞]; reason: identical unless ρ = σ = 0, where the real infimum is −∞ and −log Λ is undefined in the source; then Λ = 0 and H_min = +∞
--   - encoding: infimum over λ ∈ ℝ in (B1) → infimum of max(λ, 0) in [0, ∞], as for Λ; reason: same convention on both sides of (B1); differs from the real infimum only when the source's −log is undefined (ρ̃ = 0 with P_A ⊗ σ̃ = 0)
--   - encoding: τ₁⁺(U_B) → operators σ̃ ∈ τ₁⁺(H_B) with P_B σ̃ P_B = σ̃; reason: positive trace-class operators on U_B are exactly those of H_B supported in U_B, with the same trace
-- source:
--   arXiv:1004.1386v2, Lemma 8, p. 13

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 8 (arXiv:1004.1386v2, p. 13). Let `P_A`, `P_B` be projectors onto closed subspaces
`U_A ⊆ H_A`, `U_B ⊆ H_B`, `ρ̃ ∈ τ₁⁺(H_A ⊗ H_B)`, `σ̃ ∈ τ₁⁺(H_B)`.
(i) If `(P_A ⊗ id_B) ρ̃ (P_A ⊗ id_B) = ρ̃`, then `Λ(ρ̃|σ̃) = inf{λ ∈ ℝ | λ P_A ⊗ σ̃ ≥ ρ̃}` (B1).
(ii) If `(id_A ⊗ P_B) ρ̃ (id_A ⊗ P_B) = ρ̃`, then `Λ(ρ̃|B) = Λ(ρ̃|U_B)` (B2), the infimum (6) over
`τ₁⁺(U_B)`. Values in `[0, ∞]`. -/
theorem lemma_8 {α β : Type*} [Countable α] [Countable β] (PA : Op α) (PB : Op β)
    (hPA : IsStarProjection PA) (hPB : IsStarProjection PB) (ρ : Op (α × β)) (hρ : IsPosTC ρ)
    (σ : Op β) (hσ : IsPosTC σ) :
    (kron PA (1 : Op β) * ρ * kron PA (1 : Op β) = ρ →
      Lam ρ σ = sInf {x : ℝ≥0∞ | ∃ l : ℝ, x = ENNReal.ofReal l ∧ ρ ≤ (l : ℂ) • kron PA σ}) ∧
    (kron (1 : Op α) PB * ρ * kron (1 : Op α) PB = ρ → LamB ρ = LamSub PB ρ) := by sorry

end FurrerMinMax
