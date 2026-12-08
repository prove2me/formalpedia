-- Prove2me | Theorems.hex_45.hex_7f.Thm_AdessoDattaDiscord_eq_4
-- name    : AdessoDattaDiscord.eq_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:58.87742+00:00
-- url     : https://prove2.me/theorems/457f2e46-77bb-5af9-96a9-5e40ee752ce4
-- title:
--   Eq. (4) — closed formula $E^{\min}(A,B,C,D)$ for the Gaussian discord of every two-mode Gaussian state (corrected: value $A$ at $B=1$)
-- statement:
--   Let $\sigma$ be any physical two-mode CM (not necessarily in standard form) with invariants $A,B,C,D$ and symplectic eigenvalues $\nu_\pm$. Then
--
--   1. $\inf_{\sigma_0\ \text{pure}}\det\varepsilon=E^{\min}(A,B,C,D)$, where $\varepsilon=\alpha-\gamma(\beta+\sigma_0)^{-1}\gamma^T$ and
--   $$E^{\min}=\begin{cases}\dfrac{2C^2+(-1+B)(-A+D)+2|C|\sqrt{C^2+(-1+B)(-A+D)}}{(-1+B)^2}, & (D-AB)^2\le(1+B)C^2(A+D),\\[2mm] \dfrac{AB-C^2+D-\sqrt{C^4+(-AB+D)^2-2C^2(AB+D)}}{2B}, & \text{otherwise},\end{cases}$$
--   with $E^{\min}=A$ when $B=1$;
--   2. $\mathcal D^{\leftarrow}(\sigma)=f(\sqrt B)-f(\nu_-)-f(\nu_+)+f(\sqrt{E^{\min}})$;
--   3. $\mathcal J^{\leftarrow}(\sigma)=f(\sqrt A)-f(\sqrt{E^{\min}})$;
--   4. $E^{\min}$ depends on $C$ only through $|C|$: $E^{\min}(A,B,C,D)=E^{\min}(A,B,-C,D)$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - correction: Eq. (4): first branch [2C² + (−1+B)(−A+D) + 2|C|√(…)]/(−1+B)², which reads 0/0 at B = 1 → Emin A B C D := A when B = 1, Eq. (4) as printed for B ≠ 1; reason: boundary convention; evidence: for a physical CM, B = 1 forces γ = 0 (β is then a pure one-mode CM and σ ≥ 0 with σ+iΩ ≥ 0 decouples), so C = 0, D = A and ε = α for every seed, det ε = A; the first-branch condition holds as 0 ≤ 0. Excluded cases: none
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (4), p. 2

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin

open Matrix

namespace AdessoDattaDiscord

/-- Eq. (4) (arXiv:1003.4979v2, p. 2). For every physical two-mode CM `σ` (not only the standard
form): (i) the infimum of `det ε = det(α − γ(β + σ₀)⁻¹γᵀ)` over pure one-mode seeds `σ₀` is
`E^min(A, B, C, D)` of Eq. (4) (value `A` at `B = 1`); (ii) `D←(σ) = f(√B) − f(ν₋) − f(ν₊) + f(√E^min)`;
(iii) `J←(σ) = f(√A) − f(√E^min)`; (iv) `E^min` depends on `C` only through `|C|`. -/
theorem eq_4 (σ : CM 2) (hσ : IsPhysical σ) :
    sInf {x | ∃ σ₀ : CM1, IsPureSeed σ₀ ∧ x = (condCM σ σ₀).det} = EminCM σ ∧
    gaussianDiscord σ = entropyF (Real.sqrt (invB σ)) - entropyF (nuMinus σ) -
      entropyF (nuPlus σ) + entropyF (Real.sqrt (EminCM σ)) ∧
    gaussianClassicalCorr σ = entropyF (Real.sqrt (invA σ)) - entropyF (Real.sqrt (EminCM σ)) ∧
    ∀ A B C D : ℝ, Emin A B C D = Emin A B (-C) D := by sorry

end AdessoDattaDiscord
