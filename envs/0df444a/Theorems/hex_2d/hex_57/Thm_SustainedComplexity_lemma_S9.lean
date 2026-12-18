-- Prove2me | Theorems.hex_2d.hex_57.Thm_SustainedComplexity_lemma_S9
-- name    : SustainedComplexity.lemma_S9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:13.69542+00:00
-- url     : https://prove2.me/theorems/2d5756d3-4304-5a34-8139-a7376d013971
-- title:
--   Lemma S9 — Pr_t[‖tr_{Aᶜ}(ψ(t) − ρ_d)‖₁ ≥ ε] ≤ ε^{−2}2^{−γn+2|A|}
-- statement:
--   Let $H$ be an $n$-qubit Hamiltonian with non-degenerate spectral gaps and $\psi$ energy dispersed with constant $\gamma$. For every subsystem $A$ and every $\varepsilon>0$, $\Pr_t[\|\operatorname{tr}_{A^c}(\psi(t)-\rho_d)\|_1\ge\varepsilon]\le\varepsilon^{-2}2^{-\gamma n+2|A|}$ (Eq. (167)), $\rho_d$ the energy diagonal state of $\psi$.
--
--   Differences from the source:
--   - generalization: Pr_t[·] ≤ b, Pr_t the T → ∞ limit of the uniform probability over [0, T] → limsup_{T→∞} of the Lebesgue (outer) measure fraction of [0, T] is ≤ b (TimeFracLimsupLE); reason: the paper asserts the limit exists (quasiperiodicity, Kronecker-Weyl); a bound on the limsup implies the bound on the limit, and needs neither existence nor measurability of the event
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - encoding: non-degenerate spectral gaps → the 2nd no-resonance condition (Definition S3, k = 2) for the eigenvalues E; reason: the paper identifies them (p. 4; SM p. 5); it implies a non-degenerate spectrum
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S9, SM p. 28 (PDF 37)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S9** (late-time relaxation of a small subsystem). arXiv:2609.26885v2, Lemma S9,
SM p. 28 (PDF 37).

Let `H` be a Hamiltonian on `n` qubits (orthonormal eigenbasis `{|μ⟩}`, energies `E_μ`) with
non-degenerate spectral gaps (the 2nd no-resonance condition) and `ψ` energy dispersed with constant
`γ`. Then for every subsystem `A` and every `ε > 0`,
`Pr_t[‖tr_{Aᶜ}(ψ(t) − ρ_d)‖₁ ≥ ε] ≤ ε^{−2} 2^{−γn + 2|A|}` (Eq. (167)), with `ρ_d` the energy
diagonal state of `ψ` and `Pr_t` the long-time fraction (its `limsup`). -/
theorem lemma_S9 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (hgap : NoResonance 2 E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (A : Finset S) (ε : ℝ) (hε : 0 < ε) :
    TimeFracLimsupLE
      (fun t => ε ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ)))
      ((ε ^ 2)⁻¹ * (2 : ℝ) ^ (-γ * (Fintype.card S : ℝ) + 2 * A.card)) := by sorry

end SustainedComplexity
