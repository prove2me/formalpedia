-- Prove2me | Theorems.hex_1f.hex_f5.Thm_CalibMechDesign_lemma_C_4
-- name    : CalibMechDesign.lemma_C_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:54:39.378067+00:00
-- url     : https://prove2.me/theorems/1ff54cb4-339b-5087-b8f9-e0e6a1b04b45
-- title:
--   Lemma C.4 — the best-response payoff in a repeated mechanism equals U(τ_φ)
-- statement:
--   Let $\varphi:M\times\Omega\times E\to\Delta(A)$ be a repeated mechanism ($M,E$ finite, $\eta\in\Delta(E)$, $\varphi(m_\varnothing,\cdot)=\delta_{a_\varnothing}$), types i.i.d. $f$ independent of $\tilde\omega=(\omega,\varepsilon)\sim\mu_0\otimes\eta$, limit-of-means preferences, and let $\sigma$ be a best response (Equation 13). Let $\tau_\varphi$ be the belief distribution induced by the calibrated information structure $\pi_\varphi$ (the partition of $\Omega\times E$ into the sets $P(\tilde\omega)$ on which $\varphi(\cdot\mid\cdot,\tilde\omega)$ is constant): $\tau_\varphi=\sum_{\tilde\omega}(\mu_0\otimes\eta)(\tilde\omega)\delta_{\mu(\cdot\mid P(\tilde\omega))}$. Then the agent's payoff under $\sigma$, $\liminf_T E_\sigma[U_T]$, equals
--   $$U(\tau_\varphi)=E_{\tau_\varphi}\Big[\sum_\theta f(\theta)\max_{m\in M}\sum_{\tilde\omega}\mu(\tilde\omega)\sum_a\varphi(a\mid m,\tilde\omega)u(a,\theta,\omega)\Big].$$
--
--   Differences from the source:
--   - reading: the agent's payoff under σ → liminf_T E_σ[U_T]; reason: the payoff of a best response in the sense of (13) (PDF 28 and footnote 56)
--   - reading: Lemma C.4's context: φ, σ and π_φ from the proof of Theorem 3 → hypotheses: φ a repeated mechanism with m∅, σ a best response among the agent's behavioral strategies; π_φ the partition by φ(·|·,ω̃); reason: the lemma is stated inside the proof of Theorem 3 (PDF 47–48)
--   - encoding: P_σ on terminal histories (Ionescu-Tulcea) → the finite-horizon laws P^T (recursion (C.2)); periods indexed from 0; reason: E_σ[U_T] depends only on P^T
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Lemma C.4, p. 47 (PDF 48)

import Mathlib
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

namespace CalibMechDesign

open Filter

/-- **Lemma C.4** (Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Lemma C.4,
p. 47 (PDF 48)). Let `φ : M × Ω × E → Δ(A)` be a repeated mechanism, `σ` a best response, and
`τ_φ` the belief distribution induced by the calibrated information structure `π_φ` (the partition
of `Ω̃ = Ω × E` into the sets on which `φ(·|·,ω̃)` is constant). Then the agent's payoff under `σ`,
`liminf_T E_σ[U_T]`, equals
`U(τ_φ) = E_{τ_φ}[Σ_θ f(θ) max_m Σ_ω̃ µ(ω̃) Σ_a φ(a|m,ω̃) u(a,θ,ω)]` (C.21).

**Formalization Note.** The standing assumptions of Section 5.1 and of the proof of Theorem 3 are
hypotheses: `M`, `E` finite, `η ∈ Δ(E)`, `φ(m∅,·) = δ_{a∅}`, types i.i.d. `f` independent of
`(ω,ε)`, limit-of-means preferences, best response among the agent's behavioral strategies
(Equation 13). `τ_φ = Σ_ω̃ (µ0 ⊗ η)(ω̃) δ_{µ(·|P(ω̃))}` with `µ(·|P)` the conditional of
`µ0 ⊗ η` on the cell `P(ω̃)` (PDF 65–67). -/
theorem lemma_C_4 {Ω Θ A E M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype E] [Fintype M]
    [DecidableEq Ω] [DecidableEq A] [DecidableEq E] [DecidableEq M]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M]
    (μ0 : Ω → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (η : E → ℝ) (mnull : M) (φ : M → Ω × E → A → ℝ)
    (hφ : IsRepeatedMech a0 η mnull φ) (st : AgentStrategy Θ M A)
    (hbr : IsBestResponseAmong (priorTilde μ0 η) f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ)
      IsRepStrategy st) :
    liminf (fun T => avgPayoff (priorTilde μ0 η) f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ)
      st T) atTop = payoffCalibrated μ0 η f u φ := by sorry

end CalibMechDesign
