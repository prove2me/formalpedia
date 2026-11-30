-- Prove2me | Theorems.hex_48.hex_55.Thm_QuantumOnePCA369_PauliPCA_residual_le_mass
-- name    : QuantumOnePCA369.PauliPCA.residual_le_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:23:22.403214+00:00
-- url     : https://prove2.me/theorems/48558f94-ef39-5d4b-a822-fc52d560c94a
-- title:
--   $r_s\le\langle\psi_s|\psi_s\rangle\le\mathrm{tr}((|s\rangle\langle s|\otimes I)\rho)/\lambda$ (proof of Lemma 4.3)
-- statement:
--   Let $\rho$ be an $n$-qubit density matrix and $|\psi\rangle$ a unit eigenvector with $\rho|\psi\rangle=\lambda|\psi\rangle$, $\lambda>0$. For a prefix $s\in\{0,1\}^\ell$ with $\ell+m$ qubits split as prefix/suffix, let
--   $$|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle\in\mathbb C^{2^m}$$
--   be the block of $\psi$ on prefix $s$. Let $\tilde U_s$ be an isometry on $\mathbb C^{2^m}$ and $V_sV_s^\dagger$ an orthogonal projection on its coordinate space, and set $r_s=\|(I-V_sV_s^\dagger)\tilde U_s^\dagger|\psi_s\rangle\|_2^2$. Then
--   $$r_s\ \le\ \langle\psi_s|\psi_s\rangle\ \le\ \frac{\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)}{\lambda}.$$
--
--   These bounds are used in the proof of Lemma 4.3 to control the pruning loss of low-mass blocks by their prefix mass.
--
--   **Formalization Note** $\psi_s$ is `fun y => ψ (joinBits n s y)`, the prefix mass is `prefixMass ℓ m ρ s`, and the projection $V_sV_s^\dagger$ is a general orthogonal projection `Pj`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "In the second inequality, we used $r_s\le\langle\psi_s|\psi_s\rangle\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)/\lambda$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem residual_le_mass :
    ∀ {n ℓ m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ) (U : Matrix (Bits m) κ ℂ)
      (Pj : Matrix κ κ ℂ) (s : Bits ℓ),
      IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < lam →
      IsIsometry U → IsOrthProj Pj →
      normSq2 ((1 - Pj).mulVec (U.conjTranspose.mulVec (fun y : Bits m => ψ (joinBits n s y))))
          ≤ normSq2 (fun y : Bits m => ψ (joinBits n s y)) ∧
        normSq2 (fun y : Bits m => ψ (joinBits n s y)) ≤ prefixMass ℓ m ρ s / lam := by sorry

end QuantumOnePCA369.PauliPCA
