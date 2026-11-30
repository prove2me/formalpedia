-- Prove2me | Theorems.hex_17.hex_03.Thm_QuantumOnePCA369_PauliPCA_pauli_completeness
-- name    : QuantumOnePCA369.PauliPCA.pauli_completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:37:45.189987+00:00
-- url     : https://prove2.me/theorems/17039f8f-bd9d-52a3-996b-f87b46aa29db
-- title:
--   Pauli completeness $\sum_{x,z}\mathrm{tr}(B\sigma_{x,z})\sigma_{x,z}=2^mB$ (proof of Lemma 3.5)
-- statement:
--   For $x,z\in\{0,1\}^m$ let $\sigma_{x,z}=i^{x\cdot z}\bigotimes_{j=1}^mX^{x_j}Z^{z_j}$ be the $m$-qubit Pauli matrices, where $x\cdot z$ is the integer dot product read mod 4. Then every $2^m\times2^m$ complex matrix $B$ satisfies the Pauli expansion
--   $$\sum_{x,z\in\{0,1\}^m}\operatorname{tr}(B\,\sigma_{x,z})\,\sigma_{x,z}=2^m\,B,\qquad\text{i.e.}\qquad B=\frac1{2^m}\sum_{x,z}\operatorname{tr}(\sigma_{x,z}B)\,\sigma_{x,z}.$$
--
--   This is the completeness identity used in the proof of Lemma 3.5, the unbiasedness of the Pauli estimator: "$\frac1{2^{n-\ell}}\sum_{x,z}\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\,\sigma_{x,z}=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$". There it is applied to the block $B=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$ on the last $n-\ell$ qubits.
--
--   **Formalization Note** $\sigma_{x,z}$ is the platform definition `pauli x z`, and bit strings are `Bits m = Fin m → ZMod 2`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.5 (p. 9): "$\frac1{2^{n-\ell}}\sum_{x,z}\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$"; Pauli matrices as defined on p. 6.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem pauli_completeness :
    ∀ {m : ℕ} (B : Matrix (Bits m) (Bits m) ℂ),
      ∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • pauli x z = ((2 : ℂ) ^ m) • B := by sorry

end QuantumOnePCA369.PauliPCA
