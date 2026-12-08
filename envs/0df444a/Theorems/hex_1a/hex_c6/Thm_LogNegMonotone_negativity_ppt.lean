-- Prove2me | Theorems.hex_1a.hex_c6.Thm_LogNegMonotone_negativity_ppt
-- name    : LogNegMonotone.negativity_ppt
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:09.031952+00:00
-- url     : https://prove2.me/theorems/1ac66301-be69-5494-8c02-13fb760e9080
-- title:
--   Main result (Abstract; Eq. (8), p. 3) — the negativity is a full entanglement monotone under trace-preserving CP-PPT operations
-- statement:
--   Same operations and states as the Lemma: $(\Psi_i)_{i\in I}$ is a finite family of linear maps from operators on $A\otimes B$ to operators on $A'\otimes B'$, each $\Psi_i$ and each $\Gamma\circ\Psi_i\circ\Gamma$ is completely positive, and $\sum_i\Psi_i$ is trace preserving. Let $\rho$ be a density matrix, $p_i=\operatorname{tr}\Psi_i(\rho)$ and $\rho_i=\Psi_i(\rho)/p_i$. Then
--   $$\sum_{i:\,p_i>0}p_i\,N(\rho_i)\le N(\rho),\qquad N(\sigma)=\frac{\|\sigma^\Gamma\|_1-1}{2},$$
--   and, as in Eq. (8),
--   $$\sum_i\|\Psi_i(\rho)^\Gamma\|_1\le\|\rho^\Gamma\|_1 .$$
--
--   Differences from the source:
--   - reading: 'PPT operations' (p. 1: operations that 'map the set of positive partial transpose states into itself', Ref. [12]) → Rains's class: every Ψ_i completely positive and Γ∘Ψ_i∘Γ completely positive, with Σ_i Ψ_i trace preserving; reason: the proof on p. 3 uses exactly 'CP-PPT maps' Ψ_i with Ψ_i^Γ applied as positive maps through Eq. (7); for the larger class of PPT-preserving operations the negativity can increase (arXiv:1711.03835, Theorem 10; platform Open item Intakethird100.P19.negativity_notMonotone)
--   - encoding: ρ_i = Ψ_i(ρ)/tr Ψ_i(ρ) obtained with probability p_i = tr Ψ_i(ρ) → outcomes with p_i = 0 contribute 0 to the average (instrumentAverage); reason: ρ_i is undefined when p_i = 0; the term p_i·E(ρ_i) is read as 0
--   - encoding: operators on finite-dimensional Hilbert spaces; a family {Ψ_i} → complex matrices over finite index types in a fixed product basis; a finite index type ι; ℂ-linear maps; complete positivity as positivity of id_k ⊗ Ψ for every k ∈ ℕ; reason: the paper works with matrices, traces and finite sums throughout; these are the standard finite-dimensional notions
--   - reading: the abstract's 'the negativity does not increase on average under the same set of operations' → two conclusions: the selective average of N (Eq. (1)) and the trace-norm inequality Σ_i ||Ψ_i(ρ)^Γ||_1 ≤ ||ρ^Γ||_1 of Eq. (8); reason: Eq. (8) is the paper's proof of the claim and is the form the Lemma's proof uses; both are stated
-- source:
--   arXiv:quant-ph/0505071v2, Main result: the negativity is an entanglement monotone under PPT operations (Abstract; Eq. (8), p. 3)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Entanglement

/-- arXiv:quant-ph/0505071v2, main result (Abstract; Eq. (8), p. 3): the negativity does not
increase on average under trace-preserving CP-PPT operations. For every finite family `Ψ_i` of
linear maps from operators on `A ⊗ B` to operators on `A' ⊗ B'` with each `Ψ_i` and each
`Γ ∘ Ψ_i ∘ Γ` completely positive and `Σ_i Ψ_i` trace preserving, and every density matrix `ρ`:
`Σ_{i : p_i > 0} p_i N(Ψ_i(ρ)/p_i) ≤ N(ρ)` with `N(σ) = (‖σ^Γ‖₁ − 1)/2`, and (Eq. (8))
`Σ_i ‖Ψ_i(ρ)^Γ‖₁ ≤ ‖ρ^Γ‖₁`. -/
theorem negativity_ppt {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hΨ : IsCPPTInstrument Ψ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    instrumentAverage negativity (fun i => Ψ i ρ) ≤ negativity ρ ∧
      ∑ i, traceNorm (partialTransposeFirst (Ψ i ρ)) ≤ traceNorm (partialTransposeFirst ρ) := by sorry

end LogNegMonotone
