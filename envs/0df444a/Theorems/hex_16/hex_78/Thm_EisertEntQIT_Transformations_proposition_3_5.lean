-- Prove2me | Theorems.hex_16.hex_78.Thm_EisertEntQIT_Transformations_proposition_3_5
-- name    : EisertEntQIT.Transformations.proposition_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:47.129775+00:00
-- url     : https://prove2.me/theorems/1678f03c-37a7-5320-bbe0-748b6c3ad9cc
-- title:
--   Proposition 3.5 — every pure decomposition of σ induces a decomposition ρ = Σ μ_i ρ_i with Σ_j η_{ij} E_k(φ_{ij}) ≤ E_k(ψ_i)
-- statement:
--   Let $\sigma,\rho\in\mathcal S(\mathcal H)$ with $\sigma\to\rho$ under LOCC. Then for any decomposition $\sigma=\sum_{i=1}^n\mu_i|\psi_i\rangle\langle\psi_i|$ of $\sigma$ in terms of pure states there exist states $\rho_1,\dots,\rho_n$ with $\rho=\sum_{i=1}^n\mu_i\rho_i$ and, for each $i$, a decomposition $\rho_i=\sum_j\eta_{i,j}|\varphi_{i,j}\rangle\langle\varphi_{i,j}|$ in terms of pure states with $\sum_j\eta_{i,j}E_k(|\varphi_{i,j}\rangle)\le E_k(|\psi_i\rangle)$ for all $k=1,\dots,N$ and all $i$ (Eq. (3.27)).
--
--   Differences from the source:
--   - encoding: a decomposition Σ_i μ_i|ψ_i⟩⟨ψ_i| of a state in terms of pure states → IsPureDecomp: finitely many unit vectors, weights μ_i > 0 summing to 1; reason: finite decompositions in finite dimension; a zero-weight term is not part of a decomposition
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.5, p. 60

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.5** (Eisert, arXiv:quant-ph/0610253v1, p. 60, PDF 70). Let `σ, ρ ∈ S(H)` with
`σ → ρ` under LOCC. Then for any decomposition `σ = Σ_{i=1}^n μ_i |ψ_i⟩⟨ψ_i|` of `σ` in terms of
pure states there are a decomposition `ρ = Σ_{i=1}^n μ_i ρ_i` of `ρ` into states `ρ_i` and for
each `i` a decomposition `ρ_i = Σ_j η_{i,j} |φ_{i,j}⟩⟨φ_{i,j}|` in terms of pure states with
`Σ_j η_{i,j} E_k(|φ_{i,j}⟩) ≤ E_k(|ψ_i⟩)` for all `k = 1, …, N` and all `i` (Eq. (3.27)). -/
theorem proposition_3_5 {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (hσρ : LOCCReach σ ρ)
    (n : ℕ) (μ : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (Fin N × Fin N))
    (hdec : IsPureDecomp σ μ ψ) :
    ∃ ρi : Fin n → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      (∀ i, IsDensityMatrix (ρi i)) ∧ ρ = ∑ i, (μ i : ℂ) • ρi i ∧
      ∀ i, ∃ (r : ℕ) (η : Fin r → ℝ) (φ : Fin r → EuclideanSpace ℂ (Fin N × Fin N)),
        IsPureDecomp (ρi i) η φ ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ N → ∑ j, η j * Ek (φ j) k ≤ Ek (ψ i) k := by sorry

end EisertEntQIT.Transformations
