-- Prove2me | Theorems.hex_42.hex_3f.Thm_KeylQIT_TwoQubit_proposition_5_2_1
-- name    : KeylQIT.TwoQubit.proposition_5_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:52.716585+00:00
-- url     : https://prove2.me/theorems/423fa333-1940-53d8-a937-3758935c639e
-- title:
--   Proposition 5.2.1 — a Bell diagonal state is entangled iff its highest eigenvalue $\lambda$ exceeds $1/2$, and then $E_F(\rho)=H\big(\tfrac12+\sqrt{\lambda(1-\lambda)}\big)$
-- statement:
--   Let $\rho$ be a Bell diagonal two-qubit state, $\rho=\sum_{j=0}^3\lambda_j|\Phi_j\rangle\langle\Phi_j|$, and let $\lambda$ be its highest eigenvalue. Then $\rho$ is entangled (not separable) if and only if $\lambda>1/2$; and if $\lambda>1/2$, its entanglement of formation is $E_F(\rho)=H\big(\tfrac12+\sqrt{\lambda(1-\lambda)}\big)$ (Eq. (5.24)), with $H$ the binary entropy in bits. Both clauses are stated, the first in both directions.
--
--   Differences from the source:
--   - encoding: states on finite dimensional Hilbert spaces H ⊗ K (H = ℂ², resp. ℂ^d) → complex matrices indexed by finite types (Fin 2 × Fin 2, resp. ι × ι with d = card ι); a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); vectors are EuclideanSpace elements; reason: finite dimension; same instances
--   - reading: E_vN(ψ) = −tr(tr_H ρ ln tr_H ρ) printed with the natural logarithm in (5.3), p. 62 → E_vN in bits (−tr σ log₂ σ, σ = tr_H |ψ⟩⟨ψ|); reason: the book is inconsistent: (5.14)–(5.16), (5.24), (5.28), (5.39), (5.43) and Figures 5.1–5.3 use log₂ (E_F = 1 for a Bell state; E_F(ψ) = H(…) with H in bits in (5.15)); the stated formulas hold only in base 2
--   - encoding: E_F(ρ) = inf over decompositions ρ = Σ_j p_j |ψ_j⟩⟨ψ_j| into a convex sum of pure states (5.13) → real sInf of {Σ_j p_j E_vN(ψ_j)} over finite families (p_j ≥ 0, Σ p_j = 1, ‖ψ_j‖ = 1, ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|); reason: for a density matrix the set is nonempty (spectral decomposition) and bounded below by 0, so the real infimum is the book's; attainment is not assumed
--   - encoding: entangled = not separable, separable: ρ = Σ_j λ_j ρ_j^(1) ⊗ ρ_j^(2) with states ρ_j^(k), λ_j > 0 (Definition 2.2.5) → ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ (finite convex combination, weights w_j ≥ 0, Σ w_j = 1, density matrices on each factor); reason: zero-weight terms can be dropped and Σ λ_j = tr ρ = 1, so both define the same set of states
--   - reading: Φ₀ = ½(|11⟩ + |00⟩), Φ_j = i(1 ⊗ σ_j)Φ₀ (3.3), p. 24, said on the same page to form an orthonormal basis → Φ₀ = (|11⟩ + |00⟩)/√2, Φ_j = i(1 ⊗ σ_j)Φ₀; reason: ½ gives norm 1/√2, contradicting the orthonormality stated on p. 24; Bell diagonal states are defined there by their eigenvectors Φ_j, which fixes the same class of states under either prefactor
--   - encoding: Bell diagonal state: a density matrix with eigenvectors Φ_j and eigenvalues 0 ≤ λ_j ≤ 1, Σ λ_j = 1 (p. 24), i.e. ρ = Σ_j λ_j |Φ_j⟩⟨Φ_j| → IsBellDiagonal ρ: IsDensityMatrix ρ and ρ = Σ_j w_j |Φ_j⟩⟨Φ_j| for some real w; reason: positivity and trace one force w_j ∈ [0, 1], Σ w_j = 1; same states
--   - encoding: highest eigenvalue λ of ρ → highestEigenvalue ρ = sSup (spectrum ℝ ρ); reason: the real spectrum of a hermitian matrix is its finite nonempty set of eigenvalues; sSup is its maximum
--   - encoding: binary entropy H(x) = −x log₂ x − (1 − x) log₂(1 − x) (5.16) → QAlgorithms.binEntropy2 x = Real.binEntropy x / Real.log 2 (0 log 0 = 0); reason: same function on [0, 1], where every argument in these statements lies
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 5.2.1, p. 69

import Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
import Definitions.hex_14.hex_ca.Def_KeylQIT_TwoQubit_Concurrence

open scoped Matrix ComplexOrder

namespace KeylQIT.TwoQubit

/-- **Proposition 5.2.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 5.2.1, p. 69). A Bell diagonal state `ρ` is entangled (not
separable, Definition 2.2.5) iff its highest eigenvalue `λ` is greater than `1/2`. In this case the
entanglement of formation of `ρ` is `E_F(ρ) = H(1/2 + √(λ(1 − λ)))`, Eq. (5.24), with `H` the
binary entropy in bits (5.16). -/
theorem proposition_5_2_1 (ρ : Matrix Q2 Q2 ℂ) (hρ : IsBellDiagonal ρ) :
    (¬ QAlgorithms.Entanglement.IsSeparableDensity ρ ↔ 1 / 2 < highestEigenvalue ρ) ∧
      (1 / 2 < highestEigenvalue ρ →
        entanglementOfFormation ρ =
          QAlgorithms.binEntropy2
            (1 / 2 + Real.sqrt (highestEigenvalue ρ * (1 - highestEigenvalue ρ)))) := by sorry

end KeylQIT.TwoQubit
