-- Prove2me | Theorems.hex_1a.hex_01.Thm_QuantumOnePCA369_PauliPCA_density_spike_decomposition
-- name    : QuantumOnePCA369.PauliPCA.density_spike_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:55.159996+00:00
-- url     : https://prove2.me/theorems/1a019108-84da-5c2b-b5f0-b1e497bf9039
-- title:
--   $\rho=\lambda_1\psi\psi^\dagger+\nu$ with $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$, $\|\nu\|_\infty\le\lambda_2$
-- statement:
--   Let $\rho$ be an $N\times N$ positive semidefinite (e.g. density) matrix with $N\ge2$ and eigenvalues $\lambda_1\ge\lambda_2\ge\cdots\ge0$, and assume the top eigenvalue is simple, $\lambda_2<\lambda_1$. Let $|\psi\rangle$ be a unit top eigenvector, $\rho|\psi\rangle=\lambda_1|\psi\rangle$, and put
--
--   $$\nu=\rho-\lambda_1|\psi\rangle\langle\psi| .$$
--
--   Then
--
--   1. $\nu\succeq0$;
--   2. $\langle\psi|\nu|\psi\rangle=0$;
--   3. $\|\nu\|_\infty\le\lambda_2$.
--
--   Consequently $\rho=\lambda_1|\psi\rangle\langle\psi|+\nu$ is a spiked matrix in the sense of Lemmas 4.1 and 4.2, with spectral tolerance $\lambda_1-\|\nu\|_\infty\ge\lambda_1-\lambda_2=\Delta$. This is how the paper applies its perturbation lemmas to the unknown state of Theorem 1.1 and Lemma 4.3. Together with `spiked_model_spectrum` (the converse), it identifies the tolerance $\Delta$ with the eigengap.
--
--   **Formalization Note** $\lambda_1,\lambda_2$ are `eigenvalues₀` at indices $0,1$ (decreasing order). The norm is the $L^2$ operator norm. The proof uses the platform theorems `top_eigvec_complement_rayleigh` and `hermitian_opnorm_le_of_rayleigh`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.3 (p. 15): "Let $\Delta,\eta>0$, and $\rho$ be an unknown $n$-qubit quantum state with top eigenvector $|\psi\rangle$, top eigenvalue (of multiplicity one) at least $1-\eta$, and spectral gap at least $\Delta$", and its proof (p. 16): "$\hat\rho_s=\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s+\xi_s=\lambda\tilde U_s^\dagger|\psi_s\rangle\langle\psi_s|\tilde U_s+(\langle s|\otimes\tilde U_s^\dagger)\nu(|s\rangle\otimes\tilde U_s)+\xi_s$", i.e. $\rho=\lambda|\psi\rangle\langle\psi|+\nu$ in the form required by Lemma 4.1 (p. 12: $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$, $\lambda-\|\nu\|_\infty\ge\Delta$).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem density_spike_decomposition :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian), ρ.PosSemidef → ∀ (h1 : 1 < Fintype.card n) (ψ : n → ℂ), star ψ ⬝ᵥ ψ = 1 → ρ *ᵥ ψ = (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • ψ → hρ.eigenvalues₀ ⟨1, h1⟩ < hρ.eigenvalues₀ ⟨0, by omega⟩ → (ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)).PosSemidef ∧ star ψ ⬝ᵥ ((ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)) *ᵥ ψ) = 0 ∧ ‖ρ - (hρ.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • vecMulVec ψ (star ψ)‖ ≤ hρ.eigenvalues₀ ⟨1, h1⟩ := by sorry

end QuantumOnePCA369.PauliPCA
