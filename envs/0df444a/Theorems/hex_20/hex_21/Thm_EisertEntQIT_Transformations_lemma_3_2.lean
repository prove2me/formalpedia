-- Prove2me | Theorems.hex_20.hex_21.Thm_EisertEntQIT_Transformations_lemma_3_2
-- name    : EisertEntQIT.Transformations.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:42.135171+00:00
-- url     : https://prove2.me/theorems/2021feba-0135-5cc5-90ab-7ead6f748795
-- title:
--   Lemma 3.2 — rank-two states with locally distinguishable components: σ → ρ under LOCC iff |ψ⟩⟨ψ| → |φ⟩⟨φ|
-- statement:
--   Let $\lambda\in(0,1)$, let $|\psi\rangle,|\varphi\rangle$ be unit vectors of entangled pure states, and $|\eta\rangle,|\phi\rangle\in\mathcal H_A$, $|\xi\rangle,|\nu\rangle\in\mathcal H_B$ unit vectors with $\langle\eta|\mathrm{tr}_B[|\psi\rangle\langle\psi|]|\eta\rangle=0$, $\langle\phi|\mathrm{tr}_B[|\varphi\rangle\langle\varphi|]|\phi\rangle=0$, $\langle\xi|\mathrm{tr}_A[|\psi\rangle\langle\psi|]|\xi\rangle=0$, $\langle\nu|\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]|\nu\rangle=0$. For $\sigma=\lambda|\psi\rangle\langle\psi|+(1-\lambda)|\eta\rangle\langle\eta|_A\otimes|\xi\rangle\langle\xi|_B$ and $\rho=\lambda|\varphi\rangle\langle\varphi|+(1-\lambda)|\phi\rangle\langle\phi|_A\otimes|\nu\rangle\langle\nu|_B$ (Eqs. (3.11)-(3.12)): $\sigma\to\rho$ under LOCC if and only if $|\psi\rangle\langle\psi|\to|\varphi\rangle\langle\varphi|$ under LOCC.
--
--   Differences from the source:
--   - reading: ⟨ξ|_B(tr_B[|ψ⟩⟨ψ|])|ξ⟩_B = 0 and ⟨ν|_B(tr_B[|φ⟩⟨φ|])|ν⟩_B = 0 → ⟨ξ|tr_A[|ψ⟩⟨ψ|]|ξ⟩ = 0 and ⟨ν|tr_A[|φ⟩⟨φ|]|ν⟩ = 0; reason: ξ, ν are vectors of H_B, while tr_B[·] is an operator on H_A; the reduced state on H_B is tr_A[·] (typo; the A-side conditions use tr_B correctly)
--   - encoding: local pure states |η⟩⟨η|_A, |ξ⟩⟨ξ|_B, |ϕ⟩⟨ϕ|_A, |ν⟩⟨ν|_B → unit vectors η, ϕ ∈ ℂ^N, ξ, ν ∈ ℂ^N and the product projector pureDensity (kronVec η ξ); reason: Lean convention; the same instances
--   - encoding: pure states in S(H) → |ψ⟩⟨ψ| = QAlgorithms.pureDensity ψ with a unit vector ψ ∈ ℂ^N ⊗ ℂ^N (index Fin N × Fin N, Alice first); reason: Lean convention; the same instances
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 3.2, p. 58

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Lemma 3.2** (Eisert, arXiv:quant-ph/0610253v1, p. 58, PDF 68). Consider the states of rank two
`σ = λ|ψ⟩⟨ψ| + (1 − λ)|η⟩⟨η|_A ⊗ |ξ⟩⟨ξ|_B` and `ρ = λ|φ⟩⟨φ| + (1 − λ)|ϕ⟩⟨ϕ|_A ⊗ |ν⟩⟨ν|_B`
(Eqs. (3.11)-(3.12)), `λ ∈ (0, 1)`, where `|ψ⟩⟨ψ|`, `|φ⟩⟨φ|` are entangled pure states with
`⟨η|tr_B[|ψ⟩⟨ψ|]|η⟩ = 0`, `⟨ϕ|tr_B[|φ⟩⟨φ|]|ϕ⟩ = 0`, `⟨ξ|tr_A[|ψ⟩⟨ψ|]|ξ⟩ = 0`,
`⟨ν|tr_A[|φ⟩⟨φ|]|ν⟩ = 0`. Then `σ → ρ` under LOCC iff `|ψ⟩⟨ψ| → |φ⟩⟨φ|` under LOCC. -/
theorem lemma_3_2 {N : ℕ} (t : ℝ) (ht : 0 < t ∧ t < 1)
    (ψ φ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hψent : ¬ IsProductVec ψ) (hφent : ¬ IsProductVec φ)
    (η ξ ϕ ν : EuclideanSpace ℂ (Fin N))
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) (hϕ : ‖ϕ‖ = 1) (hν : ‖ν‖ = 1)
    (h1 : fidPure (traceRight (pureDensity ψ)) η = 0)
    (h2 : fidPure (traceRight (pureDensity φ)) ϕ = 0)
    (h3 : fidPure (traceLeft (pureDensity ψ)) ξ = 0)
    (h4 : fidPure (traceLeft (pureDensity φ)) ν = 0) :
    LOCCReach ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec η ξ))
        ((t : ℂ) • pureDensity φ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec ϕ ν)) ↔
      LOCCReach (pureDensity ψ) (pureDensity φ) := by sorry

end EisertEntQIT.Transformations
