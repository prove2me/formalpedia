-- Prove2me | Theorems.hex_19.hex_e3.Thm_DiasRalphCVRepeater_output_state
-- name    : DiasRalphCVRepeater.output_state
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:04.089229+00:00
-- url     : https://prove2.me/theorems/19e387fc-a8f6-56f1-bb2e-4477b218e6b3
-- title:
--   State after the loss and the NLA, and the output state, eqs. (20), (24)-(25)
-- statement:
--   Let $\alpha,\beta\in\mathbb C$, $\chi\in[0,1)$, $\eta\in[0,1]$, $g>0$. Put $\gamma=\alpha-\beta$ and $c=\sqrt{(1-\chi^2)/\pi}\,e^{\frac12|\gamma|^2(\chi^2-1)}$, the amplitude of (19).
--
--   1. The beam splitter (39) maps $c|\chi\gamma\rangle_B\otimes|0\rangle_C$ to $c\,|\sqrt\eta\chi\gamma\rangle_B\otimes|\sqrt{1-\eta}\chi\gamma\rangle_C$. Its $B$ factor is (20).
--   2. $\hat T_1=\hat\Pi_1g^{\hat n}$ maps $c|\sqrt\eta\chi\gamma\rangle$ to $\sqrt{\frac{1-\chi^2}{1+g^2}}\frac1{\sqrt\pi}e^{\frac12|\gamma|^2(\chi^2-1-\eta\chi^2)}\big(|0\rangle+g\sqrt\eta\chi\gamma|1\rangle\big)$ (24).
--   3. Applying $D(g\sqrt\eta\chi\beta)$ to (24) gives $|\psi_{out}(\beta)\rangle$ (25).
--
--   Differences from the source:
--   - reading: (20): 'The state then passes through a lossy channel', written as a single-mode state of B → the two-mode output of the beam splitter (39) with the environment C, a product c|√ηχγ⟩_B ⊗ |√(1−η)χγ⟩_C; reason: the environment is left in an independent coherent state; (20) is the B factor of the product
--   - reading: the input to the lossy channel is the teleported state → the amplitude c|χγ⟩ of (19) as printed, without the unimodular factor of the teleported-state milestone; reason: the loss, the NLA and the displacement are linear, so the constant factor e^{(β̄α − βᾱ)/2} rides through (20)-(25) unchanged
--   - reading: (24)-(25) write the NLA gain as g₁ in the amplitude and g in the displacement D(g√ηχβ₁) → one gain g in both places; reason: p. 7: the displacement is 'scaled by the gain of the NLA g₁', so g = g₁; (27) and (29) are written with g
--   - generalization: channel transmission η ∈ (0,1] → η ∈ [0,1]; reason: adds the fully lossy channel η = 0; specializes to every η ∈ (0,1]
--   - encoding: single-mode states and operators on the Fock space l²(ℕ); D(γ) = exp(γa† − γ̄a) → coefficient vectors ℕ → ℂ in the number basis; D(γ) through the published Fock matrix Dependency50.P39.displacementMatrix (normal-ordered, D(γ)|0⟩ = |γ⟩), coherent states through Dependency50.P39.coherentCoefficient; reason: the number basis is an orthonormal basis of l²; same states and operators, no photon-number cutoff
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, State after the NLA and output state, eqs. (20), (24)-(25) (pp. 6-7, unlabelled), pp. 6-7

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_af.hex_38.Def_DiasRalphCVRepeater_Loss
import Definitions.hex_ca.hex_56.Def_DiasRalphCVRepeater_NLA
import Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eqs. (20), (24), (25) (pp. 6-7): for `α, β ∈ ℂ`, `χ ∈ [0,1)`,
`η ∈ [0,1]`, `g > 0`, with `γ = α − β` and `c = √((1−χ²)/π) e^{½|γ|²(χ²−1)}` (the amplitude of (19)),
(a) the beam splitter (39) maps `c|χγ⟩_B ⊗ |0⟩_C` to `c |√η χγ⟩_B ⊗ |√(1−η) χγ⟩_C`, whose `B` factor
  is (20);
(b) `T̂₁ = Π̂₁ g^{n̂}` maps `c|√η χγ⟩` to
  `√((1−χ²)/(1+g²)) (1/√π) e^{½|γ|²(χ²−1−ηχ²)} (|0⟩ + g√η χ γ|1⟩)` (24);
(c) displacing that by `D(g√η χ β)` gives `|ψ_out(β)⟩` (25). -/
theorem output_state (α β : ℂ) (χ η g : ℝ) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hg : 0 < g) :
    (lossBS η ((((Real.sqrt ((1 - χ ^ 2) / Real.pi) *
          Real.exp ((1 / 2) * Complex.normSq (α - β) * (χ ^ 2 - 1)) : ℝ) : ℂ)) •
          coherent ((χ : ℂ) * (α - β))) =
      fun b e => (((Real.sqrt ((1 - χ ^ 2) / Real.pi) *
          Real.exp ((1 / 2) * Complex.normSq (α - β) * (χ ^ 2 - 1)) : ℝ) : ℂ)) *
        coherent ((Real.sqrt η : ℂ) * χ * (α - β)) b *
        coherent ((Real.sqrt (1 - η) : ℂ) * χ * (α - β)) e) ∧
    (nla g 1 ((((Real.sqrt ((1 - χ ^ 2) / Real.pi) *
          Real.exp ((1 / 2) * Complex.normSq (α - β) * (χ ^ 2 - 1)) : ℝ) : ℂ)) •
          coherent ((Real.sqrt η : ℂ) * χ * (α - β))) =
      (outPrefactor α χ η g β : ℂ) •
        (numState 0 + (((g * Real.sqrt η * χ : ℝ) : ℂ) * (α - β)) • numState 1)) ∧
    (displace (((g * Real.sqrt η * χ : ℝ) : ℂ) * β)
        ((outPrefactor α χ η g β : ℂ) •
          (numState 0 + (((g * Real.sqrt η * χ : ℝ) : ℂ) * (α - β)) • numState 1)) =
      psiOut α χ η g β) := by sorry

end DiasRalphCVRepeater
