-- Prove2me | Theorems.hex_36.hex_99.Thm_QuantumOnePCA369_PauliPCA_pauli_expectation_bound
-- name    : QuantumOnePCA369.PauliPCA.pauli_expectation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:23.019346+00:00
-- url     : https://prove2.me/theorems/3699c629-724c-5adf-9293-620f4e2a0ee1
-- title:
--   Pauli expectations: $\mathrm{tr}(\sigma_{x,z}\rho)\in\mathbb R$ and $|\mathrm{tr}(\sigma_{x,z}\rho)|\le\mathrm{tr}\rho$ for $\rho\succeq0$
-- statement:
--   Let $\rho\succeq0$ be a positive semidefinite $2^n\times2^n$ matrix and $x,z\in\mathbb F_2^n$. Then the Pauli expectation $\mathrm{tr}(\sigma_{x,z}\rho)$ is real and bounded by the trace:
--
--   $$\mathrm{Im}\,\mathrm{tr}(\sigma_{x,z}\rho)=0,\qquad\big|\mathrm{tr}(\sigma_{x,z}\rho)\big|\le\mathrm{tr}\,\rho .$$
--
--   For a quantum state ($\mathrm{tr}\rho=1$) the expectation of a $\pm1$-valued Pauli measurement therefore lies in $[-1,1]$. Applied to the unnormalized post-measurement state, this is the bound $|\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\,\rho)|\le\mathrm{tr}(|s\rangle\langle s|\otimes I\,\rho)$. That bound controls the variance terms in Lemma 3.6, in particular the second-moment bound $\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\rho)^2\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)^2$.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z`. The proof writes $\mathrm{tr}(\sigma\rho)=\mathrm{tr}(P_0\rho)-\mathrm{tr}(P_1\rho)$ with the spectral projections from `pauli_measurement_projections`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 3, line 12 (p. 10): "Measure final $n-\ell$ qubits in $\sigma_{x,A_rx+c_r}$ basis; observe $O^{(r,x,j)}\in\{\pm1\}$", and proof of Lemma 3.6 (p. 11): "$\mathbb E[(\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}-\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho))^2|A,c]\pi_s(x)^2\preceq\dots\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)\pi_s(x)^2$" and "$\sum_x\mathbb E\,\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)^2\pi_s(x)^2\preceq\dots$".

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pauli_expectation_bound :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), ρ.PosSemidef → (pauli x z * ρ).trace.im = 0 ∧ |(pauli x z * ρ).trace.re| ≤ ρ.trace.re := by sorry

end QuantumOnePCA369.PauliPCA
