-- Prove2me | Theorems.hex_1d.hex_92.Thm_EntPurification_eq_43_bell_diagonal
-- name    : EntPurification.eq_43_bell_diagonal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:39.070481+00:00
-- url     : https://prove2.me/theorems/1d92f364-e8fb-596b-92f7-089e155423b6
-- title:
--   Sec. IV.A, Eq. (43): $C_A(\rho_{Bell})=C_B(\rho_{Bell})=C_1(\Lambda_\rho)=1-H(1-\lambda)$
-- statement:
--   For every probability vector $(p_0,\dots,p_3)$, the Bell-diagonal state $\rho_{Bell}=\sum_ip_i|\Psi_i\rangle\langle\Psi_i|$ ($|\Psi_i\rangle=(1\otimes\sigma_i)|\Psi_0\rangle$) and the Pauli channel $\Lambda_\rho(X)=\sum_ip_i\sigma_iX\sigma_i$ satisfy
--   $$C_A(\rho_{Bell})=C_B(\rho_{Bell})=C_1(\Lambda_\rho)=1-H(1-\lambda),$$
--   where $\lambda$ is the sum of the two largest $p_i$ and $H$ the binary entropy.
--
--   Differences from the source:
--   - encoding: Ψ₁, Ψ₂, Ψ₃ and σ₁, σ₂, σ₃ in an unspecified order → σ₀..σ₃ = 1, X, Y, Z and Ψᵢ = (1 ⊗ σᵢ)Ψ₀; reason: every formula is symmetric under permuting the labels 1, 2, 3 together
--   - encoding: max over M_A/M_B (Eq. (36)); sup over ensembles (Eq. (39)) → sSup over finite-outcome POVMs (Fin k) and finite ensembles of density matrices (Fin k); reason: the sets are nonempty and bounded above by 1
--   - encoding: λ, the sum of the two largest probabilities pᵢ → twoLargestSum p = max over i ≠ j of pᵢ + pⱼ; reason: the same number
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Sec. IV.A, Eq. (43) (C_A of Bell-diagonal states), p. 8

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. IV.A, Eq. (43), pp. 8-9.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Sec. IV.A, Eq. (43)** (pp. 8-9). For the Bell-diagonal state `ρ_Bell = ∑ᵢ pᵢ |Ψᵢ⟩⟨Ψᵢ|` and
the Pauli channel `Λ_ρ(X) = ∑ᵢ pᵢ σᵢ X σᵢ`:
`C_A(ρ_Bell) = C_B(ρ_Bell) = C₁(Λ_ρ) = 1 − H(1 − λ)`, `λ` the sum of the two largest `pᵢ`. -/
theorem eq_43_bell_diagonal (p : Fin 4 → ℝ) (hp : IsProbVec p) :
    CA (bellDiag p) = CB (bellDiag p) ∧ CA (bellDiag p) = C1 (pauliChannel p) ∧
    C1 (pauliChannel p) = 1 - binaryEntropy (1 - twoLargestSum p) := by sorry

end EntPurification
