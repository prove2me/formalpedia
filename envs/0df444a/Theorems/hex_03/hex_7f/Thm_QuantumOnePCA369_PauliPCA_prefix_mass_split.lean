-- Prove2me | Theorems.hex_03.hex_7f.Thm_QuantumOnePCA369_PauliPCA_prefix_mass_split
-- name    : QuantumOnePCA369.PauliPCA.prefix_mass_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:57.493042+00:00
-- url     : https://prove2.me/theorems/037fde76-7ace-5c98-9f69-0f18be3cc831
-- title:
--   Prefix mass decomposition (proof of Lemma 4.3)
-- statement:
--   Let $\rho=\lambda|\psi\rangle\langle\psi|+\nu$ be a matrix on $n$ qubits with $\lambda\in\mathbb R$. Let $s\in\{0,1\}^\ell$ be a prefix and write $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle$ for the block of $|\psi\rangle$ at $s$, a vector on the remaining $m$ qubits. Let $\tilde U\in\mathbb C^{2^m\times w}$ have orthonormal columns and put $\tilde\Pi=\tilde U\tilde U^\dagger$. Then the prefix mass decomposes as
--
--   $$\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)=\lambda\,\langle\psi_s|\tilde\Pi|\psi_s\rangle+\lambda\,\big\|(I-\tilde\Pi)|\psi_s\rangle\big\|_2^2+\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\nu\big).$$
--
--   This is the mass identity in the proof of Lemma 4.3. The mass of the prefix is split into the part of the top eigenvector retained in the current subspace $\tilde U_s$, the part already lost, and the noise mass. The identity is used to compare the denominator $\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$ in the Lemma 4.2 noise term with the quantities of the compressed block.
--
--   **Formalization Note** The prefix mass is `prefixMass ℓ m ρ s`, the real part of the trace of `prefixBlock ℓ m ρ s` $=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$, and $|\psi_s\rangle$ is `fun y => ψ (joinBits n s y)`. The retained part is written $\langle\psi_s|\tilde\Pi|\psi_s\rangle=\|\tilde U^\dagger\psi_s\|_2^2$. The identity holds for any $\nu$, with no positivity assumption.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "Also observe that $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)=\lambda\langle\psi_s|\tilde U_s\tilde U_s^\dagger|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\operatorname{tr}(|s\rangle\langle s|\otimes I\nu)$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem prefix_mass_split :
    ∀ {n ℓ m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ν : Matrix (Bits n) (Bits n) ℂ)
      (ψ : Bits n → ℂ) (lam : ℝ) (s : Bits ℓ) (Ut : Matrix (Bits m) κ ℂ),
      IsIsometry Ut →
      prefixMass ℓ m ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) s =
        lam * normSq2 (Ut.conjTranspose.mulVec (fun y : Bits m => ψ (joinBits n s y))) +
        lam * normSq2 ((1 - Ut * Ut.conjTranspose).mulVec (fun y : Bits m => ψ (joinBits n s y))) +
        (Matrix.trace (prefixBlock ℓ m ν s)).re := by sorry

end QuantumOnePCA369.PauliPCA
