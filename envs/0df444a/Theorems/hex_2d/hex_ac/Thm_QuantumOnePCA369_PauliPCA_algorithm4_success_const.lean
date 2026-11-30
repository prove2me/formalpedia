-- Prove2me | Theorems.hex_2d.hex_ac.Thm_QuantumOnePCA369_PauliPCA_algorithm4_success_const
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_success_const
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:03.784787+00:00
-- url     : https://prove2.me/theorems/2dac2e51-cd3c-5f2f-9936-e64b1d838eb6
-- title:
--   Algorithm 4 succeeds up to a constant factor in $\varepsilon$
-- statement:
--   There are universal constants $C_M$ and $C_0$ such that the following holds. Let $n\ge1$ and let $\rho$ be an $n$-qubit density matrix with a unit eigenvector $\psi$, $\rho\psi=\lambda\psi$, $\lambda\ge1-\eta$, and spectral gap at least $\Delta$ in the sense that
--   $$\langle w|\rho|w\rangle\le(\lambda-\Delta)\|w\|^2\qquad\text{for all }w\perp\psi .$$
--   Let $\Delta,\eta,\varepsilon,\delta>0$ with $\varepsilon\le\eta$. Then Algorithm 4 with parameters $n,\Delta,\eta,\varepsilon,\delta$ and constant $C_M$ outputs $\hat\psi$ with
--   $$\Pr\big[\,|\langle\hat\psi|\psi\rangle|^2\ge 1-C_0\,\varepsilon\,\big]\ \ge\ 1-\delta .$$
--
--   This is exactly what the proof of Lemma 4.3 in the source establishes: its final display reads $1-|\langle\psi|\hat\psi\rangle|^2\lesssim\varepsilon+k^2n^3\log(\cdot)/(\Delta M)$. Running Algorithm 4 with $\varepsilon/C_0$ in place of $\varepsilon$ gives the guarantee $1-\varepsilon$ of Lemma 4.3 with the same asymptotic copy count and running time.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 15–17); the proof establishes $1-|\langle\psi|\hat\psi\rangle|^2\lesssim\varepsilon$, i.e. up to a universal constant

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_success_const :
    ∃ CM C₀ : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (ψ : Bits n → ℂ) (lam Δ η ε δ : ℝ),
      1 ≤ n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 1 - η ≤ lam →
      (∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) →
      0 < Δ → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
      1 - δ ≤ (alg4 ch CM n Δ η ε δ).prob ρ
        (fun r y => 1 - C₀ * ε ≤ Complex.normSq (braket ((alg4 ch CM n Δ η ε δ).output r y).toVec ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
