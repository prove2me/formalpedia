-- Prove2me | Theorems.hex_31.hex_92.Thm_SustainedComplexity_lemma_S15
-- name    : SustainedComplexity.lemma_S15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:16.895081+00:00
-- url     : https://prove2.me/theorems/319202ff-9374-5c91-b5cf-18c4ea565665
-- title:
--   Lemma S15 — mean-square weak ETH and E[|ψ⟩⟨ψ|] = g_β give temporal-thermal equivalence with probability ≥ 1 − ε^{−1}η2^{|A|+1}
-- statement:
--   Let $H$ be a Hamiltonian with inverse temperature $\beta$ and eigenstates $\{|\mu\rangle\}$, and $\mathcal E$ an ensemble of product states with $\mathbb E_{\psi\sim\mathcal E}[|\psi\rangle\langle\psi|]=g_\beta$; $q_\mu=\langle\mu|g_\beta|\mu\rangle$; $\varepsilon,\eta>0$. If $\sum_\mu q_\mu(\langle\mu|O_A|\mu\rangle-\operatorname{tr}(O_Ag_\beta))^2\le\eta^2$ (Eq. (204)) for every observable $O_A$ supported in $A$ with $\|O_A\|_{\rm op}\le1$, then $\psi\sim\mathcal E$ satisfies temporal-thermal equivalence under $H$ on $A$ up to $\varepsilon$ error in trace distance with probability at least $1-\varepsilon^{-1}\eta2^{|A|+1}$.
--
--   Differences from the source:
--   - encoding: H with eigenstates {|μ⟩} → an orthonormal eigenbasis u of H; q_μ and ρ_d refer to u; reason: the lemma does not assume a non-degenerate spectrum
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - encoding: an ensemble E of product states → any probability law ν of the single-qubit unit vectors (w_v)_v, the state being ⊗_v |w_v⟩; first moment entrywise; reason: every distribution over product pure states is such a law
--   - generalization: temporal-thermal equivalence up to ε (½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ ≤ ε, Definition S6) → ½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ < ε; reason: the strict event is contained in the paper's; the proof (Markov on the complement event ≥ ε) gives it
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S15, SM p. 34 (PDF 43)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
import Definitions.hex_bb.hex_bd.Def_SustainedComplexity_Thermalization
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S15** (temporal-thermal equivalence from a variant of weak ETH).
arXiv:2609.26885v2, Lemma S15, SM p. 34 (PDF 43).

Let `H` be a Hamiltonian with eigenstates `{|μ⟩}` (an orthonormal eigenbasis), `β` an inverse
temperature, and `E` an ensemble of product pure states (any probability law `ν` of the single-qubit
factors) whose first moment `E_{ψ∼E}[|ψ⟩⟨ψ|]` is the Gibbs state `g_β`. Let `q_μ = ⟨μ|g_β|μ⟩` and
`ε, η > 0`. If `∑_μ q_μ (⟨μ|O_A|μ⟩ − tr(O_A g_β))² ≤ η²` (Eq. (204)) for every observable `O_A`
supported in `A` with `‖O_A‖_op ≤ 1`, then with probability at least `1 − ε^{−1} η 2^{|A|+1}` over
`ψ ∼ E`, `ψ` satisfies temporal-thermal equivalence on `A` up to `ε` in trace distance:
`½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ < ε`. -/
theorem lemma_S15 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (A : Finset S)
    (ν : Measure (S → QubitSphere)) [IsProbabilityMeasure ν]
    (hmom : ∀ x y, ∫ w, ketbra (prodVec w) x y ∂ν = gibbs β H x y)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : ∀ O : Op A, O.IsHermitian → opNorm O ≤ 1 →
      ∑ μ, (expect (u μ) (gibbs β H)).re *
        ((expect (u μ) (embedOp A O)).re - ((embedOp A O * gibbs β H).trace).re) ^ 2 ≤ η ^ 2) :
    1 - ε⁻¹ * η * (2 : ℝ) ^ (A.card + 1) ≤
      (ν {w | traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) / 2 < ε}).toReal := by sorry

end SustainedComplexity
