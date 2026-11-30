-- Prove2me | Theorems.hex_06.hex_c0.Thm_QuantumOnePCA369_PauliPCA_prefix_born_marginal
-- name    : QuantumOnePCA369.PauliPCA.prefix_born_marginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:07.686653+00:00
-- url     : https://prove2.me/theorems/06c091fa-6b26-53d6-926c-57343ea5d5be
-- title:
--   Prefix outcome probability: $\Pr[y_{1..\ell}=s]=\mathrm{tr}(|s\rangle\langle s|\otimes I\,\rho)$
-- statement:
--   Let $\ell+m=n$ and $s\in\mathbb F_2^\ell$. Consider a product Pauli measurement of $n$ qubits whose first $\ell$ qubits are measured in the computational ($Z$) basis, and whose remaining qubits are measured in arbitrary single-qubit Pauli bases. Let $p(y)=\mathrm{Re}\,\mathrm{tr}\big(\rho\bigotimes_jP^{(\theta_j)}_{y_j}\big)$ be the Born weight of outcome $y\in\mathbb F_2^n$. Then the total weight of the outcomes whose first $\ell$ bits equal $s$ is the prefix mass of $\rho$:
--
--   $$\sum_{y\,:\,y_{1..\ell}=s}p(y)=\mathrm{Re}\,\mathrm{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)=\mathrm{Re}\,\mathrm{tr}\big((\langle s|\otimes I)\rho(|s\rangle\otimes I)\big).$$
--
--   For a quantum state this says $\Pr[\text{prefix outcome}=s]=\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$, whatever bases are used on the suffix qubits. The paper uses this probability throughout Section 3, notably as the second-moment bound $\mathbb E[\mathbf 1\{s^{(r,x,j)}=s\}(O^{(r,x,j)})^2]=\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$ in Lemma 3.6. The theorem identifies the platform's `prefixMass` with this Born probability.
--
--   **Formalization Note** `prefixMass ℓ m ρ s` is the real part of the trace of the block `prefixBlock ℓ m ρ s`, $(\langle s|\otimes I)\rho(|s\rangle\otimes I)$. `bornProb ρ θ y` is $\mathrm{Re}\,\mathrm{tr}(\rho P_y)$, and `prefixBits ℓ y` is the first $\ell$ bits of $y$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 3 (p. 10), where the first $\ell$ qubits are measured in the computational basis with outcome $s^{(r,x,j)}$; proof of Lemma 3.6 (p. 11): "$\mathbb E[(\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}-\dots)^2|A,c]\preceq\dots\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$", where $\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)=\Pr[s^{(r,x,j)}=s]$; §2 (p. 6): product spectral projections $\bigotimes_j\frac{I+(-1)^{y_j}\sigma_j}2$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem prefix_born_marginal :
    ∀ {n ℓ m : ℕ}, ℓ + m = n → ∀ (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), (∀ j : Fin n, j.val < ℓ → θ j = PauliBasis.Z) → ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * bornProb ρ θ y = prefixMass ℓ m ρ s := by sorry

end QuantumOnePCA369.PauliPCA
