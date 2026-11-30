-- Prove2me | Theorems.hex_06.hex_14.Thm_QuantumOnePCA369_PauliPCA_quantum_one_pca_const
-- name    : QuantumOnePCA369.PauliPCA.quantum_one_pca_const
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:59:40.385674+00:00
-- url     : https://prove2.me/theorems/06149f68-02f3-5d41-a45f-f9d3bc389e2d
-- title:
--   Quantum 1-PCA with Pauli measurements, up to a constant factor in $\varepsilon$
-- statement:
--   There are universal constants $C_M, C_0, C, a$ such that the following holds. Let $n\ge1$ and let $\rho$ be an $n$-qubit density matrix with sorted eigenvalues $\lambda=\lambda_1>\lambda_2\ge\cdots$, and let $\psi$ be a unit vector with $\rho\psi=\lambda\psi$. Put $\Delta=\lambda-\lambda_2$ and $\eta=\max(1-\lambda,\varepsilon)$, and let $\varepsilon,\delta>0$.
--
--   Algorithm 4, run with parameters $n,\Delta,\eta,\varepsilon,\delta$ and constant $C_M$, is a non-adaptive single-copy Pauli-measurement protocol with the following properties:
--
--   1. It uses $N\le\big\lceil C\,\frac{2^n\eta^2}{\Delta^3\varepsilon^3}\,L^a D\big\rceil$ copies.
--   2. Every run takes time at most $C\big\lceil\frac{2^n}{\varepsilon}\big(\frac{\eta}{\Delta\varepsilon}\big)^aL^aD\big\rceil$.
--   3. Every run outputs a unit vector $\hat\psi$.
--   4. With probability at least $1-\delta$ the output satisfies
--   $$|\langle\hat\psi|\psi\rangle|^2\ \ge\ 1-C_0\,\varepsilon .$$
--
--   Here $L=n+\log(2+1/\varepsilon)+\log(2+1/\Delta)+\log(2+\eta)$ and $D=\log(2+1/\delta)$.
--
--   This is Theorem 1.1 with the accuracy guarantee in the form the source's proof establishes: up to a universal constant factor in $\varepsilon$. Replacing $\varepsilon$ by $\varepsilon/C_0$ in the algorithm's input recovers the guarantee $1-\varepsilon$ at the same asymptotic cost.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Theorem 1.1 (p. 2) as established by Lemmas 4.3 and 4.4 (pp. 15–18), whose proofs give fidelity $1-O(\varepsilon)$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem quantum_one_pca_const :
    ∃ CM C₀ C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (hρ : IsDensity ρ) (ψ : Bits n → ℂ) (ε δ : ℝ),
      let lam := sortedEig hρ.1.isHermitian 0
      let lam₂ := sortedEig hρ.1.isHermitian 1
      let Δ := lam - lam₂
      let η := max (1 - lam) ε
      let P := alg4 ch CM n Δ η ε δ
      1 ≤ n → lam₂ < lam → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < ε → 0 < δ →
      P.copies ≤ ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : P.Rand) (y : P.Copy → Bits n),
          (P.runTime r y : ℝ) ≤
              C * ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
            normSq2 (P.output r y).toVec = 1) ∧
        1 - δ ≤ P.prob ρ (fun r y => 1 - C₀ * ε ≤ Complex.normSq (braket (P.output r y).toVec ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
