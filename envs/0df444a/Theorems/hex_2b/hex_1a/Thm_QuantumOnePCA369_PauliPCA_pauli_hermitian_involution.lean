-- Prove2me | Theorems.hex_2b.hex_1a.Thm_QuantumOnePCA369_PauliPCA_pauli_hermitian_involution
-- name    : QuantumOnePCA369.PauliPCA.pauli_hermitian_involution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:07:30.592522+00:00
-- url     : https://prove2.me/theorems/2b1aea52-a589-5964-94dd-ed8d250689f9
-- title:
--   Paulis are Hermitian involutions: $\sigma_{x,z}^\dagger=\sigma_{x,z}$, $\sigma_{x,z}^2=I$
-- statement:
--   For all $x,z\in\mathbb F_2^n$, the Pauli matrix $\sigma_{x,z}=i^{\,x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$ is Hermitian and squares to the identity:
--
--   $$\sigma_{x,z}^\dagger=\sigma_{x,z},\qquad \sigma_{x,z}^2=I .$$
--
--   So every $\sigma_{x,z}$ is a Hermitian unitary with eigenvalues $\pm1$. This is the fact behind the Preliminaries' description of Pauli measurements: $\frac{I\pm\sigma}{2}$ are complementary orthogonal projections, and measuring in the $\sigma_{x,z}$ basis gives an outcome $O\in\{\pm1\}$ with $\mathbb E\,O=\mathrm{tr}(\sigma_{x,z}\rho)$. The phase $i^{x\cdot z}$, with the integer dot product, is exactly what makes $\sigma_{x,z}$ Hermitian.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z` from `Def_QuantumOnePCA369_PauliPCA_Basic`, i.e. `iPow (dot4 x z) • tensorQ (fun j => pauliXZ (x j) (z j))`, and $\dagger$ is `conjTranspose`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 Preliminaries (p. 6): "The $n$-site Pauli matrices consist of all $n$-fold tensor products of $X,Y,Z,I$ ... For a Pauli $\sigma=\otimes_j\sigma_j$ with all non-identity components, the resulting rank-1 spectral projections may be written $\bigotimes_{j=1}^n\big(\frac{I+(-1)^{y_j}\sigma_j}{2}\big)$, $y\in\mathbb F_2^n$. We may alternatively parameterize the Pauli matrices by $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_hermitian_involution :
    ∀ {n : ℕ} (x z : Bits n), (pauli x z)ᴴ = pauli x z ∧ pauli x z * pauli x z = 1 := by sorry

end QuantumOnePCA369.PauliPCA
