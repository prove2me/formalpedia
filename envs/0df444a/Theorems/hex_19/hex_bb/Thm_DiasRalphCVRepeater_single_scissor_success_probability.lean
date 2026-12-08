-- Prove2me | Theorems.hex_19.hex_bb.Thm_DiasRalphCVRepeater_single_scissor_success_probability
-- name    : DiasRalphCVRepeater.single_scissor_success_probability
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.369987+00:00
-- url     : https://prove2.me/theorems/19bb871f-436d-5a51-8880-cd6a0e5ed88a
-- title:
--   Success probability of the single-scissor protocol, eq. (27)
-- statement:
--   For every coherent input $\alpha\in\mathbb C$, every $\chi\in[0,1)$, $\eta\in[0,1]$ and $g>0$:
--
--   - every output vector $|\psi_{out}(\beta)\rangle$ of (25) is square-summable;
--   - $\beta\mapsto\langle\psi_{out}(\beta)|\psi_{out}(\beta)\rangle$ is Lebesgue integrable on $\mathbb C$;
--   - the success probability (26) is
--   $$P=\int_{\mathbb C}\langle\psi_{out}(\beta)|\psi_{out}(\beta)\rangle\,d^2\beta=-\frac{(\chi^2-1)\big(\chi^2(\eta g^2+\eta-1)+1\big)}{(g^2+1)\big((\eta-1)\chi^2+1\big)^2}.$$
--
--   $P$ does not depend on $\alpha$.
--
--   Differences from the source:
--   - reading: (24)-(25) write the NLA gain as g₁ in the amplitude and g in the displacement D(g√ηχβ₁) → one gain g in both places; reason: p. 7: the displacement is 'scaled by the gain of the NLA g₁', so g = g₁; (27) and (29) are written with g
--   - generalization: channel transmission η ∈ (0,1] → η ∈ [0,1]; reason: adds the fully lossy channel η = 0; specializes to every η ∈ (0,1]
--   - encoding: d²β, the outcome measure of the dual-homodyne measurement; ⟨ψ|ψ⟩ and ⟨X⟩, ⟨X²⟩ as expectations → Lebesgue measure (volume) on ℂ ≅ ℝ²; series ∑ₙ over Fock coefficients, with their convergence and the integrability in β stated as conclusions; reason: the paper's normalisation ∫|β⟩⟨β|d²β/… uses d²β = d(Re β)d(Im β); the convergence and integrability clauses only exclude the junk values of tsum and the Bochner integral, the paper takes them for granted
--   - encoding: single-mode states and operators on the Fock space l²(ℕ); D(γ) = exp(γa† − γ̄a) → coefficient vectors ℕ → ℂ in the number basis; D(γ) through the published Fock matrix Dependency50.P39.displacementMatrix (normal-ordered, D(γ)|0⟩ = |γ⟩), coherent states through Dependency50.P39.coherentCoefficient; reason: the number basis is an orthonormal basis of l²; same states and operators, no photon-number cutoff
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Success probability of the single-scissor protocol, eq. (27) (p. 7, unlabelled), p. 7

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output

open MeasureTheory

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (27) (p. 7): for every coherent input `α ∈ ℂ`, `χ ∈ [0,1)`,
`η ∈ [0,1]`, `g > 0`, every `|ψ_out(β)⟩` of (25) is in `ℓ²`, `β ↦ ⟨ψ_out(β)|ψ_out(β)⟩` is Lebesgue
integrable on `ℂ`, and
`P = ∫ ⟨ψ_out(β)|ψ_out(β)⟩ d²β = −(χ²−1)(χ²(ηg²+η−1)+1) / ((g²+1)((η−1)χ²+1)²)`. -/
theorem single_scissor_success_probability (α : ℂ) (χ η g : ℝ) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hg : 0 < g) :
    (∀ β : ℂ, Summable (fun n => ‖psiOut α χ η g β n‖ ^ 2)) ∧
    Integrable (fun β : ℂ => normSq (psiOut α χ η g β)) ∧
    successProb α χ η g =
      -(χ ^ 2 - 1) * (χ ^ 2 * (η * g ^ 2 + η - 1) + 1) /
        ((g ^ 2 + 1) * ((η - 1) * χ ^ 2 + 1) ^ 2) := by sorry

end DiasRalphCVRepeater
