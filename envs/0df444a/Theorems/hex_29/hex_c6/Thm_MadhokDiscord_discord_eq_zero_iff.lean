-- Prove2me | Theorems.hex_29.hex_c6.Thm_MadhokDiscord_discord_eq_zero_iff
-- name    : MadhokDiscord.discord_eq_zero_iff
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.856753+00:00
-- url     : https://prove2.me/theorems/29c6c552-ce34-58e2-a540-b16a449f5be4
-- title:
--   Nullity condition — $\mathcal D(\rho_{AB})=0$ iff $\rho_{AB}=\sum_ip_i\rho_{A|i}\otimes|\lambda_i\rangle\langle\lambda_i|$
-- statement:
--   For every bipartite density matrix $\rho_{AB}$: $\mathcal D(\rho_{AB})=0$ if and only if there are an orthonormal basis $\{|\lambda_i\rangle\}$ of $\mathcal H_B$, weights $p_i\ge0$ and density matrices $\rho_{A|i}$ on $A$ with $\rho_{AB}=\sum_ip_i\rho_{A|i}\otimes|\lambda_i\rangle\langle\lambda_i|$ (such a basis diagonalizes $\rho_B=\sum_ip_i|\lambda_i\rangle\langle\lambda_i|$; the weights sum to one because $\rho$ has trace one).
--
--   Differences from the source:
--   - reading: ρ_AB = Σ_i p_i ρ_{A|i} ⊗ |λ_i⟩⟨λ_i| 'in the basis which diagonalizes ρ_B' ('block diagonal in its own eigenbasis') → ∃ orthonormal basis lam of B, p ≥ 0 and density matrices σ_i with ρ = Σ_i p_i σ_i ⊗ |lam_i⟩⟨lam_i|; reason: when ρ_B is degenerate its diagonalizing basis is not unique and a universal reading is false; any such basis diagonalizes ρ_B, so the existential form is the paper's condition
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Nullity condition, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Nullity condition** (Madhok, Datta, arXiv:1008.4135v2, p. 3): `D(ρ_AB) = 0` if and only if
`ρ_AB = Σ_i p_i ρ_{A|i} ⊗ |λ_i⟩⟨λ_i|` for some orthonormal basis `{|λ_i⟩}` of `B` (which then
diagonalizes `ρ_B = Σ_i p_i |λ_i⟩⟨λ_i|`), probabilities `p_i ≥ 0` and density matrices `ρ_{A|i}`
on `A`. -/
theorem discord_eq_zero_iff {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    discord ρ = 0 ↔
      ∃ (lam : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (p : B → ℝ) (σ : B → Matrix A A ℂ),
        (∀ i, 0 ≤ p i) ∧ (∀ i, QAlgorithms.IsDensityMatrix (σ i)) ∧
        ρ = ∑ i, (p i : ℂ) • Matrix.kronecker (σ i) (QAlgorithms.pureDensity (lam i)) := by sorry

end MadhokDiscord
