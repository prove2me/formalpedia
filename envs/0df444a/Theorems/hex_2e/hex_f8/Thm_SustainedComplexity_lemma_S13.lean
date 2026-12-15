-- Prove2me | Theorems.hex_2e.hex_f8.Thm_SustainedComplexity_lemma_S13
-- name    : SustainedComplexity.lemma_S13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:17.181701+00:00
-- url     : https://prove2.me/theorems/2ef839e5-4f43-596f-8e5f-58c83edde0f4
-- title:
--   Lemma S13 — (ε, η)-weak ETH on A w.r.t. {|⟨μ|ψ⟩|²} implies (η + ε/2)-approximate temporal-thermal equivalence on A
-- statement:
--   Let $H$ be a Hamiltonian with inverse temperature $\beta$ and eigenstates $\{|\mu\rangle\}$, $\psi$ an initial state, $\varepsilon,\eta>0$. If $H$ satisfies the $(\varepsilon,\eta)$-weak ETH on a region $A$ with respect to $\{|\langle\mu|\psi\rangle|^2\}_\mu$, then $\psi$ satisfies $(\eta+\varepsilon/2)$-approximate temporal-thermal equivalence under $H$ on $A$: $\frac12\|\operatorname{tr}_{A^c}(\rho_d-g_\beta)\|_1\le\eta+\varepsilon/2$.
--
--   Differences from the source:
--   - encoding: H with eigenstates {|μ⟩} → an orthonormal eigenbasis u of H; weak ETH, p_μ and ρ_d all refer to u; reason: the lemma does not assume a non-degenerate spectrum; it is stated for every eigenbasis
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - encoding: observables O_A supported in A → O_A ⊗ I_{Aᶜ} for a Hermitian operator O_A on the qubits of A; reason: meaning of "supported in A"
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S13, SM p. 31 (PDF 40)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
import Definitions.hex_bb.hex_bd.Def_SustainedComplexity_Thermalization
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S13** (temporal-thermal equivalence from weak ETH). arXiv:2609.26885v2, Lemma S13,
SM p. 31 (PDF 40).

Let `H` be a Hamiltonian with eigenstates `{|μ⟩}` (an orthonormal eigenbasis), `β` an inverse
temperature, `ψ` a pure state and `ε, η > 0`. If `H` satisfies the `(ε, η)`-weak ETH on the region
`A` with respect to `{|⟨μ|ψ⟩|²}_μ`, then `ψ` satisfies `(η + ε/2)`-approximate temporal-thermal
equivalence under `H` on `A`: `½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ ≤ η + ε/2`. -/
theorem lemma_S13 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (ψ : Vec S) (hψ : IsUnitVec ψ)
    (A : Finset S) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : WeakETH ε η β H u A (fun μ => ‖braket (u μ) ψ‖ ^ 2)) :
    TemporalThermalEquiv (η + ε / 2) β H u ψ A := by sorry

end SustainedComplexity
