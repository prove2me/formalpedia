-- Prove2me | Theorems.hex_3a.hex_56.Thm_PauliMixedness_Randomized_Aux_outcome_facts
-- name    : PauliMixedness.Randomized.Aux.outcome_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:34.34914+00:00
-- url     : https://prove2.me/theorems/3a563839-38dd-5e45-887b-9fd567da316e
-- title:
--   Pauli basis outcomes form a distribution with Fourier coefficients $\alpha_P(S)$
-- statement:
--   Let $N\ge1$, let $\rho$ be a density matrix on $N$ qubits and $P\in\{X,Y,Z\}^N$ a Pauli setting, and let $r_{\rho,P}(x)=\operatorname{Re}\operatorname{Tr}(M^P_x\rho)$ be the Born mass of outcome $x\in\mathbb F_2^N$. Then
--
--   1. $r_{\rho,P}(x)\ge0$ for every $x$ and $\sum_x r_{\rho,P}(x)=1$;
--   2. for every $S\subseteq[N]$, $\sum_x r_{\rho,P}(x)\chi_S(x)=\alpha_P(S)=\operatorname{Re}\operatorname{Tr}(P^S\rho)$.
--
--   Moreover, for the maximally mixed state $\rho_{\rm mm}=I/2^N$ every outcome has mass $2^{-N}$.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, Observation 2.3 p.6, §3.3 and Observation 3.2 pp.10-11

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

namespace PauliMixedness.Randomized.Aux

/-- §3.3 and Observation 2.3: for a density matrix the Born masses of a Pauli basis
measurement form a probability distribution whose character sums are the Pauli
coefficients α_P(S); for the maximally mixed state the distribution is uniform. -/
theorem outcome_facts (N : ℕ) (hN : 1 ≤ N) :
    (∀ ρ : Operator N, QAlgorithms.IsDensityMatrix ρ → ∀ P : Setting N,
      (∀ x, 0 ≤ outcomeMass ρ P x) ∧ (∑ x, outcomeMass ρ P x = 1) ∧
      ∀ S : Finset (Fin N), ∑ x, outcomeMass ρ P x * chi S x = basisCoeff ρ P S) ∧
    (∀ (P : Setting N) (x : Cube N), outcomeMass (maximallyMixed N) P x = ((2 : ℝ)^N)⁻¹) := by sorry

end PauliMixedness.Randomized.Aux
