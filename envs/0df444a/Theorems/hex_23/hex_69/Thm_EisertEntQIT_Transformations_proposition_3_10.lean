-- Prove2me | Theorems.hex_23.hex_69.Thm_EisertEntQIT_Transformations_proposition_3_10
-- name    : EisertEntQIT.Transformations.proposition_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:49.626757+00:00
-- url     : https://prove2.me/theorems/23691895-4770-5299-ab35-bf175b195530
-- title:
--   Proposition 3.10 (corrected: Kraus operators on H_A⊗K_A, H_B⊗K_B, jointly normalized, realizing σ⊗ψ̃ ↦ ρ⊗ψ̃) — Kraus structure of ELOCC
-- statement:
--   Let $\sigma,\rho\in\mathcal S(\mathcal H)$ with $\sigma\to\rho$ under ELOCC. Then there are a finite-dimensional bipartite space $\mathcal K=\mathcal K_A\otimes\mathcal K_B$, a unit vector $|\tilde\psi\rangle\in\mathcal K$ and operators $A_1,\dots,A_K$ on $\mathcal H_A\otimes\mathcal K_A$ and $B_1,\dots,B_K$ on $\mathcal H_B\otimes\mathcal K_B$ with $\sum_k(A_k\otimes B_k)^\dagger(A_k\otimes B_k)=1$, such that $\sum_k(A_k\otimes B_k)(\sigma\otimes|\tilde\psi\rangle\langle\tilde\psi|)(A_k\otimes B_k)^\dagger=\rho\otimes|\tilde\psi\rangle\langle\tilde\psi|$, and for every decomposition $\sigma=\sum_{i=1}^n\mu_i|\psi_i\rangle\langle\psi_i|$ of $\sigma$ in terms of pure states and all $k,i$: $(A_k\otimes B_k)(|\psi_i\rangle\otimes|\tilde\psi\rangle)=|\varphi_i^{(k)}\rangle\otimes|\tilde\psi\rangle$ for some $|\varphi_i^{(k)}\rangle\in\mathrm{range}[\rho]$ (Eq. (3.53)).
--
--   Differences from the source:
--   - correction: Kraus operators A_k : H_A → H_A and B_k : H_B → H_B → A_k on H_A ⊗ K_A and B_k on H_B ⊗ K_B; reason: as printed, (A_k ⊗ B_k)|ψ_i⟩ ⊗ |ψ̃⟩ ∝ |φ⟩ ⊗ |ψ̃⟩ holds for any A_k, B_k (they do not touch K), so the proposition says nothing; the proof uses the Kraus operators of the separable operation acting on σ ⊗ |ψ̃⟩⟨ψ̃|, and in ELOCC Alice acts on H_A ⊗ K_A (p. 62)
--   - correction: Σ_k A_k†A_k = 1_A and Σ_k B_k†B_k = 1_B → Σ_k (A_k ⊗ B_k)†(A_k ⊗ B_k) = 1; reason: trace preservation of a separable operation is the joint condition; Eq. (1.23)'s pair is neither necessary (Alice measures {P_1, P_2}, Bob applies unitaries U_k: Kraus P_k ⊗ U_k, but Σ U_k†U_k = 2·1) nor sufficient (A_k = B_k = 1/√2, k = 1, 2: Σ (A_k⊗B_k)†(A_k⊗B_k) = 1/2), and an LOCC operation in general has no product Kraus representation with both marginal sums equal to 1
--   - correction: (no realization clause in the statement) → Σ_k (A_k⊗B_k)(σ ⊗ |ψ̃⟩⟨ψ̃|)(A_k⊗B_k)† = ρ ⊗ |ψ̃⟩⟨ψ̃|; reason: the proof starts from "the separable operation realizing E(σ ⊗ |ψ̃⟩⟨ψ̃|) = … = ρ [⊗ |ψ̃⟩⟨ψ̃|]"; without it the existence claim does not refer to σ → ρ
--   - reading: (A_k ⊗ B_k)|ψ_i⟩ ⊗ |ψ̃⟩ ∝ |φ_i^(k)⟩ ⊗ |ψ̃⟩ with |φ_i^(k)⟩ ∈ H_A appropriate state vectors → (A_k ⊗ B_k)(|ψ_i⟩ ⊗ |ψ̃⟩) = |φ⟩ ⊗ |ψ̃⟩ for a vector |φ⟩ ∈ H; reason: |ψ_i⟩ ∈ H, so the vectors are in H (H_A is a typo); proportionality to a state vector is equality with an unnormalized vector (zero for a vanishing branch)
--   - generalization: |φ_i^(k)⟩ appropriate vectors → |φ_i^(k)⟩ ∈ range[ρ]; reason: the proof derives that (A_k ⊗ B_k)|ψ_i⟩ ⊗ |ψ̃⟩ lies in range[ρ ⊗ |ψ̃⟩⟨ψ̃|]; the stronger conclusion implies the printed one
--   - encoding: a decomposition Σ_i μ_i|ψ_i⟩⟨ψ_i| of a state in terms of pure states → IsPureDecomp: finitely many unit vectors, weights μ_i > 0 summing to 1; reason: finite decompositions in finite dimension; a zero-weight term is not part of a decomposition
--   - encoding: σ → ρ under ELOCC: a Hilbert space K = K_A ⊗ K_B and a pure state ω with σ ⊗ ω → ρ ⊗ ω under LOCC (Eqs. (3.32)-(3.33)) → ELOCCReach: finite types K_A, K_B, a unit vector w, LOCCReach (σ ⊗ |w⟩⟨w|) (ρ ⊗ |w⟩⟨w|) on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B); reason: finite-dimensional catalysts, as throughout the chapter; the book's "ω ∈ S(H)" (p. 62) is read ω ∈ S(K)
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.10, p. 65

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.10, corrected** (Eisert, arXiv:quant-ph/0610253v1, pp. 65-66, PDF 75-76). Let
`σ, ρ ∈ S(H)` with `σ → ρ` under ELOCC. Then there are a bipartite space `K = K_A ⊗ K_B`, a
state vector `|ψ̃⟩ ∈ K` and Kraus operators `A_1, …, A_K` on `H_A ⊗ K_A` and `B_1, …, B_K` on
`H_B ⊗ K_B` with `Σ_k (A_k ⊗ B_k)†(A_k ⊗ B_k) = 1` such that the separable operation
`X ↦ Σ_k (A_k ⊗ B_k) X (A_k ⊗ B_k)†` maps `σ ⊗ |ψ̃⟩⟨ψ̃|` to `ρ ⊗ |ψ̃⟩⟨ψ̃|`, and for every
decomposition `σ = Σ_{i=1}^n μ_i |ψ_i⟩⟨ψ_i|` of `σ` in terms of pure states
`(A_k ⊗ B_k)(|ψ_i⟩ ⊗ |ψ̃⟩) = |φ_i^{(k)}⟩ ⊗ |ψ̃⟩` for all `k`, `i`, with vectors
`|φ_i^{(k)}⟩ ∈ range[ρ]` (Eq. (3.53)). -/
theorem proposition_3_10 {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (h : ELOCCReach σ ρ) :
    ∃ (ka kb : Type) (_ : Fintype ka) (_ : DecidableEq ka) (_ : Fintype kb) (_ : DecidableEq kb)
      (w : EuclideanSpace ℂ (ka × kb)) (K : ℕ)
      (A : Fin K → Matrix (Fin N × ka) (Fin N × ka) ℂ)
      (B : Fin K → Matrix (Fin N × kb) (Fin N × kb) ℂ),
      ‖w‖ = 1 ∧
      ∑ k, (A k ⊗ₖ B k)ᴴ * (A k ⊗ₖ B k) = 1 ∧
      sepMap A B (catTensor σ (pureDensity w)) = catTensor ρ (pureDensity w) ∧
      ∀ (n : ℕ) (μ : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (Fin N × Fin N)),
        IsPureDecomp σ μ ψ → ∀ k i, ∃ φ : EuclideanSpace ℂ (Fin N × Fin N),
          φ.ofLp ∈ LinearMap.range (Matrix.toLin' ρ) ∧
          (A k ⊗ₖ B k) *ᵥ (catVec (ψ i) w).ofLp = (catVec φ w).ofLp := by sorry

end EisertEntQIT.Transformations
