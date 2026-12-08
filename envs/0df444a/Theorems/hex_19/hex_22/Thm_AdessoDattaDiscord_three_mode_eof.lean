-- Prove2me | Theorems.hex_19.hex_22.Thm_AdessoDattaDiscord_three_mode_eof
-- name    : AdessoDattaDiscord.three_mode_eof
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:07.939489+00:00
-- url     : https://prove2.me/theorems/19228366-b3d5-596c-9f2e-5256c96cc888
-- title:
--   Three-mode Gaussian EoF (p. 4): reductions of four-mode pure states have spectrum $\{1,1,b\}$, and $\mathcal E_G^{A|ST}=f(\sqrt{E^{\min}(\sigma_{AB})})$ (corrected: $E^{\min}=A$ at $B=1$)
-- statement:
--   Order four modes as $(A,B,S,T)$.
--
--   1. For every pure four-mode CM, the reduction $\sigma_{AST}$ has symplectic spectrum $\{1,1,b\}$ with $b=\sqrt{\det\sigma_B}$.
--   2. Every physical three-mode CM $\sigma_{AST}$ with symplectic spectrum $\{1,1,b\}$ is the reduction of a pure four-mode CM $\sigma_{ABST}$ (one ancillary mode $B$), with $\det\sigma_B=\det\sigma_{AST}=b^2$.
--   3. For every such $\sigma_{AST}$ and every pure four-mode CM $\sigma_{ABST}$ reducing to it, the Gaussian EoF across $A\,|\,ST$ is
--   $$\mathcal E_G^{A|ST}(\sigma_{AST})=f\big(\sqrt{E^{\min}(\sigma_{AB})}\big),$$
--   with $E^{\min}$ of Eq. (4) evaluated on the invariants of the reduction $\sigma_{AB}$.
--
--   Differences from the source:
--   - reading: Gaussian EoF ℰ_G: convex roof of the entropy of entanglement over decompositions into pure Gaussian states (p. 3) → gaussianEoF σ = inf {f(√det α') | σ' pure CM, σ − σ' ⪰ 0}, α' the block of mode A; reason: the paper's own CM formula ℰ_G(σ_AB) = inf_{σ'_AB ≤ σ_AB, det σ'_AB = 1} f(√det α') on p. 3; pure = all symplectic eigenvalues 1 (for two modes ⇔ det σ' = 1 for a physical σ')
--   - encoding: symplectic eigenvalues ν_i of an n-mode CM (moduli of the eigenvalues of iΩσ) → HasSymplecticSpectrum σ ν: Williamson form σ = S(⊕ⱼ νⱼ𝟙₂)Sᵀ with S Ω Sᵀ = Ω; IsPure σ: physical with all νⱼ = 1; spectra compared as multisets; reason: Williamson's theorem: for a positive-definite CM the two descriptions give the same multiset; same instances
--   - encoding: modes A, B, S, T and reductions Tr_X (σ_AST, σ_AB, σ_B) → four-mode CMs on Fin 4 × Fin 2 with (A, B, S, T) = (0, 1, 2, 3); reductions are principal submatrices (marginal τ modesAST, marginal τ modesAB, block τ 1 1); reason: the CM of a reduced Gaussian state is the principal submatrix of its modes; same instances
--   - correction: Eq. (4): first branch [2C² + (−1+B)(−A+D) + 2|C|√(…)]/(−1+B)², which reads 0/0 at B = 1 → Emin A B C D := A when B = 1, Eq. (4) as printed for B ≠ 1; reason: boundary convention; evidence: for a physical CM, B = 1 forces γ = 0 (β is then a pure one-mode CM and σ ≥ 0 with σ+iΩ ≥ 0 decouples), so C = 0, D = A and ε = α for every seed, det ε = A; the first-branch condition holds as 0 ≤ 0. Excluded cases: none
--   - reading: 'The states with CM σ_AST encompass all three-mode Gaussian states that are reductions of a four-mode pure Gaussian state. Their symplectic spectrum is of the form {1, 1, b}' → both inclusions: clause 1 (reductions have spectrum {1, 1, b}) and clause 2 (every physical CM with spectrum {1, 1, b} is such a reduction); reason: the abstract states the formula for 'all mixed three-mode Gaussian states whose normal mode decomposition includes two vacua'
--   - reading: 'first, construct a purification … Then, evaluate E^min of the marginal state σ_AB' → the formula for every purification σ_ABST; reason: the value does not depend on the purification chosen; the universal statement is the full-strength reading
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Three-mode Gaussian EoF (p. 4), p. 4

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin
import Definitions.hex_f5.hex_79.Def_AdessoDattaDiscord_GaussianEoF
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix

namespace AdessoDattaDiscord

/-- Three-mode Gaussian EoF (arXiv:1003.4979v2, p. 4). Modes `(A, B, S, T) = (0, 1, 2, 3)`.
(i) The reduction `σ_AST` of every pure four-mode CM has symplectic spectrum `{1, 1, √det σ_B}`.
(ii) Every physical three-mode CM `σ_AST` with symplectic spectrum `{1, 1, b}` is the reduction of
a pure four-mode CM, with `det σ_B = det σ_AST = b²`. (iii) For every such `σ_AST` and every pure
four-mode CM reducing to it, the Gaussian EoF across `A | ST` is `f(√E^min(σ_AB))`, `E^min` of
Eq. (4) evaluated on the two-mode reduction `σ_AB`. -/
theorem three_mode_eof :
    (∀ τ : CM 4, IsPure τ → ∃ ν : Fin 3 → ℝ,
      HasSymplecticSpectrum (marginal τ modesAST) ν ∧
        Finset.univ.val.map ν = {1, 1, Real.sqrt (block τ 1 1).det}) ∧
    (∀ (σ : CM 3) (b : ℝ) (ν : Fin 3 → ℝ), IsPhysical σ → HasSymplecticSpectrum σ ν →
      Finset.univ.val.map ν = {1, 1, b} →
      ∃ τ : CM 4, IsPure τ ∧ marginal τ modesAST = σ ∧ (block τ 1 1).det = b ^ 2 ∧
        σ.det = b ^ 2) ∧
    (∀ (σ : CM 3) (b : ℝ) (ν : Fin 3 → ℝ), IsPhysical σ → HasSymplecticSpectrum σ ν →
      Finset.univ.val.map ν = {1, 1, b} →
      ∀ τ : CM 4, IsPure τ → marginal τ modesAST = σ →
        gaussianEoF σ = entropyF (Real.sqrt (EminCM (marginal τ modesAB)))) := by sorry

end AdessoDattaDiscord
