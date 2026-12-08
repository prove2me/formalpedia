-- Prove2me | Theorems.hex_35.hex_75.Thm_AdessoDattaDiscord_eq_5_unrestricted
-- name    : AdessoDattaDiscord.eq_5_unrestricted
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:57.45659+00:00
-- url     : https://prove2.me/theorems/3575d8a7-662b-56ed-b794-0570f9e6be80
-- title:
--   Eq. (5) states: unrestricted discord (p. 4) — purification by one mode, symmetric $AS$ reduction, and $\mathcal D^{\leftarrow}$, $\mathcal J^{\leftarrow}$ equal to their Gaussian values
-- statement:
--   1. Every physical two-mode CM with $\nu_-=1$ is the reduction to $(A,B)$ of a pure three-mode CM on $(A,B,S)$ (a single ancillary mode suffices).
--   2. For the CMs of Eq. (5) ($A=D=a^2$, $B=b^2$, $C=(1-B)/2$, $1\le b\le2a-1$), the $AS$ reduction of every such purification is symmetric: $\det\sigma_A=\det\sigma_S$.
--   3. For every Gaussian state $\varrho_{AB}$ of two oscillators whose CM has the invariants of Eq. (5), the unrestricted quantum discord and one-way classical correlation of Eq. (1) (infimum over all POVMs on $B$) equal the Gaussian ones: $\mathcal D^{\leftarrow}(\varrho_{AB})=\mathcal D^{\leftarrow}(\sigma_{AB})$ and $\mathcal J^{\leftarrow}(\varrho_{AB})=\mathcal J^{\leftarrow}(\sigma_{AB})$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - encoding: symplectic eigenvalues ν_i of an n-mode CM (moduli of the eigenvalues of iΩσ) → HasSymplecticSpectrum σ ν: Williamson form σ = S(⊕ⱼ νⱼ𝟙₂)Sᵀ with S Ω Sᵀ = Ω; IsPure σ: physical with all νⱼ = 1; spectra compared as multisets; reason: Williamson's theorem: for a positive-definite CM the two descriptions give the same multiset; same instances
--   - encoding: Gaussian state ϱ_AB of two oscillators with CM σ_AB (vacuum 𝟙); von Neumann entropy in nats → ρ a density operator on the two-mode Fock space (published Advance50.P48 / Dependency50.P33 layer) with Gaussian characteristic function of covariance σ/2 in the published vacuum-𝟙/2 convention (IsGaussianWithCM); entropy = published extendedEntropyNats; reason: σ_here = 2 σ_there; same quadrature order and Ω; the same states
--   - reading: Eq. (1): inf over measurements {Π_i} on B of Σᵢ pᵢ S(ϱ_{A|i}) → infimum over POVMs with countably many outcomes (Πᵢ ≥ 0, Σᵢ Πᵢ = 𝟙 weakly on finitely supported vectors); reason: Eq. (1) is written as a discrete sum; continuous-outcome POVMs (e.g. the Gaussian ones) are limits of countable coarse-grainings with converging conditional entropy
--   - reading: 'the complementary state of modes AS is symmetric' → det σ_A = det σ_S for the AS reduction of every purification; reason: a two-mode CM is symmetric up to local symplectic operations iff its local determinants agree
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (5) states: unrestricted discord (p. 4), p. 4

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_c3.hex_7e.Def_AdessoDattaDiscord_Unrestricted

open Matrix
open QAlgorithms.Papers.Independent.Advance50.P48 (TwoKernel)

namespace AdessoDattaDiscord

/-- Eq. (5) states: unrestricted discord (arXiv:1003.4979v2, p. 4). (i) Every physical two-mode CM
with `ν₋ = 1` is the reduction to `(A, B)` of a pure three-mode CM on `(A, B, S)`. (ii) For the CMs of
Eq. (5) (`A = D = a²`, `B = b²`, `C = (1 − B)/2`, `1 ≤ b ≤ 2a − 1`) the `AS` reduction of every such
purification is symmetric, `det σ_A = det σ_S`. (iii) For every Gaussian two-oscillator state `ρ`
whose CM has the Eq. (5) invariants, the unrestricted discord and one-way classical correlation of
Eq. (1) (infimum over all POVMs on `B`) equal their Gaussian counterparts. -/
theorem eq_5_unrestricted :
    (∀ σ : CM 2, IsPhysical σ → nuMinus σ = 1 →
      ∃ τ : CM 3, IsPure τ ∧ marginal τ ![0, 1] = σ) ∧
    (∀ (a b : ℝ) (σ : CM 2), 1 ≤ b → b ≤ 2 * a - 1 → IsPhysical σ →
      invA σ = a ^ 2 → invB σ = b ^ 2 → invC σ = (1 - invB σ) / 2 → invD σ = a ^ 2 →
      ∀ τ : CM 3, IsPure τ → marginal τ ![0, 1] = σ → (block τ 0 0).det = (block τ 2 2).det) ∧
    (∀ (a b : ℝ) (σ : CM 2) (ρ : TwoKernel), 1 ≤ b → b ≤ 2 * a - 1 → IsPhysical σ →
      invA σ = a ^ 2 → invB σ = b ^ 2 → invC σ = (1 - invB σ) / 2 → invD σ = a ^ 2 →
      IsGaussianWithCM ρ σ →
      discordUnrestricted ρ = gaussianDiscord σ ∧
        classicalCorrUnrestricted ρ = gaussianClassicalCorr σ) := by sorry

end AdessoDattaDiscord
