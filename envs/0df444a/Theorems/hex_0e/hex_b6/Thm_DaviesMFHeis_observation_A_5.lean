-- Prove2me | Theorems.hex_0e.hex_b6.Thm_DaviesMFHeis_observation_A_5
-- name    : DaviesMFHeis.observation_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:55.382403+00:00
-- url     : https://prove2.me/theorems/0eb6559c-3ec3-503b-afa1-b12be6dff247
-- title:
--   Observation A.5 — a symmetric Gibbs state makes $\Delta_U$ and $\tilde\Delta_\sigma$ KMS unitary
-- statement:
--   **Observation A.5.** Let $\rho$ be a full-rank state on $n$ qubits, written as the Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ of a Hermitian $H$, and $\langle A,B\rangle_\rho=\mathrm{Tr}[\rho^{1/2}A^\dagger\rho^{1/2}B]$.
--
--   1. If $[\rho,U^{\otimes n}]=0$ for all $U\in SU(2)$, then $\langle\Delta_U(A),\Delta_U(B)\rangle_\rho=\langle A,B\rangle_\rho$ for all $U\in SU(2)$ and $A,B$, where $\Delta_U(A)=U^{\otimes n}A(U^\dagger)^{\otimes n}$.
--   2. If $[\rho,\sigma]=0$ for every permutation operator $\sigma$, then $\langle\tilde\Delta_\sigma(A),\tilde\Delta_\sigma(B)\rangle_\rho=\langle A,B\rangle_\rho$, where $\tilde\Delta_\sigma(A)=\sigma A\sigma^{-1}$.
--
--   This is what makes the symmetry representations on observables KMS unitary, so that Schur's lemma can be used with KMS-orthogonal decompositions.
--
--   **Formalization Note** The Gibbs state and KMS inner product of a general $H$ are the published `SysBathGibbs.gibbsPow` / `SysBathGibbs.kmsInner`.
--
--   Differences from the source:
--   - encoding: a full-rank density matrix ρ → ρ = e^{−βH}/Tr e^{−βH} for a Hermitian H and real β; reason: every full-rank state is of this form (H = −log ρ, β = 1), so no instance is lost
--   - encoding: (U^{⊗n}σ) X (U^{⊗n}σ)^{−1} → MFHeisGibbs.Delta U σ X = (U^{⊗n}σ) X (U^{⊗n}σ)†; reason: U^{⊗n}σ is unitary, so its inverse is its adjoint
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Observation A.5, p. 28

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_e1.hex_14.Def_SysBathGibbs_KMS

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Observation A.5** (p. 28). If the full-rank state `ρ` (here the Gibbs state `ρ ∝ e^{−βH}` of a
Hermitian `H`; every full-rank state is of this form) commutes with every `U^{⊗n}`, `U ∈ SU(2)`, then
`Δ_U` preserves the KMS inner product; if it commutes with every permutation operator, so does
`Δ̃_σ`. -/
theorem observation_A_5 (n : ℕ) (H : Op n) (hH : H.IsHermitian) (β : ℝ) :
    ((∀ U : Matrix.specialUnitaryGroup Bool ℂ,
        SysBathGibbs.gibbsPow β H 1 * tensorPow n (U : Matrix Bool Bool ℂ) =
          tensorPow n (U : Matrix Bool Bool ℂ) * SysBathGibbs.gibbsPow β H 1) →
      ∀ U : Matrix.specialUnitaryGroup Bool ℂ, ∀ A B : Op n,
        SysBathGibbs.kmsInner β H (Delta (U : Matrix Bool Bool ℂ) 1 A)
            (Delta (U : Matrix Bool Bool ℂ) 1 B) = SysBathGibbs.kmsInner β H A B) ∧
    ((∀ σ : Equiv.Perm (Fin n),
        SysBathGibbs.gibbsPow β H 1 * permU σ = permU σ * SysBathGibbs.gibbsPow β H 1) →
      ∀ σ : Equiv.Perm (Fin n), ∀ A B : Op n,
        SysBathGibbs.kmsInner β H (Delta 1 σ A) (Delta 1 σ B) =
          SysBathGibbs.kmsInner β H A B) := by sorry

end DaviesMFHeis
