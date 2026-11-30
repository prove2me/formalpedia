-- Prove2me | Theorems.hex_24.hex_58.Thm_QuantumOnePCA369_PauliPCA_signal_mass_le_block_mass
-- name    : QuantumOnePCA369.PauliPCA.signal_mass_le_block_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:32:50.73861+00:00
-- url     : https://prove2.me/theorems/2458885c-4e0f-5696-a827-59bf76b92bdd
-- title:
--   $\lambda\|P\psi\|^2\le\operatorname{tr}(P\rho)$ for $\rho=\lambda\psi\psi^\dagger+\nu$ (proof of Lemma 4.3)
-- statement:
--   Let $\rho=\lambda\,\psi\psi^\dagger+\nu$ be an $N\times N$ complex matrix, where $\psi\in\mathbb C^N$, $\lambda\in\mathbb R$ and $\nu\succeq0$. Let $P$ be an orthogonal projection ($P^\dagger=P=P^2$). Then
--
--   $$\lambda\,\|P\psi\|^2\ \le\ \operatorname{Re}\operatorname{tr}(P\rho).$$
--
--   In the proof of Lemma 4.3, $\rho$ is decomposed along its top eigenvector, and $P=|s\rangle\langle s|\otimes I$ selects the prefix $s$, so that $\|P\psi\|^2=\langle\psi_s|\psi_s\rangle$. The inequality gives $\langle\psi_s|\psi_s\rangle\le\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)/\lambda$: the signal mass of a block is controlled by its observable mass. The proof uses this to bound the losses $r_s$ on low-mass blocks.
--
--   **Formalization Note** $\psi\psi^\dagger$ is `vecMulVec ψ (star ψ)`, and $\|P\psi\|^2$ is the real part of `star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "In the second inequality, we used $r_s\le\langle\psi_s|\psi_s\rangle\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)/\lambda$." Here $\rho=\lambda|\psi\rangle\langle\psi|+\nu$ with $\nu\succeq0$ and $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle$.

import Mathlib

open scoped ComplexOrder
open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem signal_mass_le_block_mass :
    ∀ {N : ℕ} (P ν : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin N → ℂ) (lam : ℝ), Pᴴ = P → P * P = P → ν.PosSemidef → lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν)).trace.re := by sorry

end QuantumOnePCA369.PauliPCA
