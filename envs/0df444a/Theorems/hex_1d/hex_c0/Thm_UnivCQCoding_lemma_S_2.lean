-- Prove2me | Theorems.hex_1d.hex_c0.Thm_UnivCQCoding_lemma_S_2
-- name    : UnivCQCoding.lemma_S_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:58.619462+00:00
-- url     : https://prove2.me/theorems/1dc034fa-b0d3-58cb-bb0b-1d06ac5a14d6
-- title:
--   Lemma S.2 — pinching by $\sigma^{\otimes n}$ does not change unitary-invariant tests (two clauses (B4), (B5))
-- statement:
--   **Lemma S.2** (Pinching does not change the type I error under unitary-invariance). For every state $\rho_n\in\mathrm D(H^{\otimes n})$, $\sigma\in\mathrm D(H)$, $H=\mathbb C^d$, with $\sigma_n=\sigma^{\otimes n}$:
--
--   (i) for every unitary-invariant test $\Lambda_n$ ($0\le\Lambda_n\le I$, $[\Lambda_n,U^{\otimes n}]=0$ for every unitary $U$): $\operatorname{Tr}\rho_n\Lambda_n=\operatorname{Tr}\mathcal P_{\sigma^{\otimes n}}(\rho_n)\Lambda_n$ (B4);
--
--   (ii) for every $0<\mu<1$: $\alpha^U_\mu(\rho_n\|\sigma_n)=\alpha^U_\mu(\mathcal P_{\sigma_n}(\rho_n)\|\sigma_n)\ge\alpha_\mu(\mathcal P_{\sigma_n}(\rho_n)\|\sigma_n)$ (B5).
--
--   Differences from the source:
--   - encoding: $\mathcal P_{\sigma^{\otimes n}}$ (not defined in the paper) → spectral pinching $\sum_\lambda E_\lambda XE_\lambda$; reason: the standard definition, called "spectral pinching" on p. 27
--   - encoding: $\min$ in (B2), (B3) → infimum over feasible tests; reason: the minimum is attained; same value
--   - encoding: (B5) without a range for $\mu$ → $0<\mu<1$; reason: the domain of (B2)
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Lemma S.2, p. 12

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Lemma S.2** (Pinching does not change the type I error under unitary-invariance;
arXiv:2610.01941v1, Lemma S.2, p. 12). For every state `ρₙ ∈ D(H^{⊗n})`, `σ ∈ D(H)` and every
unitary-invariant test `Λₙ`,
(i) `Tr ρₙ Λₙ = Tr 𝒫_{σ^{⊗n}}(ρₙ) Λₙ` (B4); consequently
(ii) `α^U_μ(ρₙ‖σₙ) = α^U_μ(𝒫_{σₙ}(ρₙ)‖σₙ) ≥ α_μ(𝒫_{σₙ}(ρₙ)‖σₙ)` (B5), `σₙ = σ^{⊗n}`, for every
`0 < μ < 1`.

`H = ℂ^d`; a unitary-invariant test is `0 ≤ Λₙ ≤ I` with `[Λₙ, U^{⊗n}] = 0` for every unitary `U`
on `ℂ^d`; `𝒫` is the spectral pinching (`pinch`). -/
theorem lemma_S_2 (d n : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsDensity ρ)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsDensity σ) :
    (∀ Λ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsTest Λ →
        (∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Λ * tensorPow U n = tensorPow U n * Λ) →
        (ρ * Λ).trace = (pinch (tensorPow σ n) ρ * Λ).trace) ∧
      ∀ μ : ℝ, 0 < μ → μ < 1 →
        alphaMuU μ ρ (tensorPow σ n) = alphaMuU μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) ∧
          alphaMu μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) ≤
            alphaMuU μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) := by sorry

end UnivCQCoding
