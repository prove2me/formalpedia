-- Prove2me | Theorems.hex_48.hex_9d.Thm_BHPRindler_eq_92
-- name    : BHPRindler.eq_92
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:28.669226+00:00
-- url     : https://prove2.me/theorems/489d3f7d-6ed0-522d-b609-0717da0d45fd
-- title:
--   Eq. (92) — private quantum capacity of the qudit Unruh wiretap channel: $Q_p(\mathrm{id},\mathcal E)=\frac12(\log d-T_{d,z}\sum_k\cdots)$
-- statement:
--   For every integer $d\ge2$ and every $0\le z<1$, the private quantum capacity (Definition 4) of the wiretap channel whose Alice–Bob channel is the identity on the $d$-rail input $\mathbb C^d$ and whose Alice–Eve channel is the qudit Unruh channel $\mathcal E$ is
--   $$Q_p(\mathrm{id},\mathcal E)=\tfrac12I(A';C)_\rho=\tfrac12\big(\log_2d+H(C)_\rho-H(A)_\rho\big)=\tfrac12\Big(\log_2d-T_{d,z}\sum_{k=1}^\infty\binom{d+k-1}{k}kz^{k-1}\log_2\frac{d+k-1}{k}\Big),$$
--   where $\rho=(\mathrm{id}\otimes\mathcal E_c)(\Phi_d)$ ($\Phi_d$ purifies $\pi_A$), all entropies involved are finite and the series converges.
--
--   Differences from the source:
--   - reading: log → Real.logb 2; reason: capacities are in qubits/bits per channel use (Figs. 6–8, standing assumption)
--   - encoding: series Σ_{k=1}^∞ → tsum over k′ = k − 1 ∈ ℕ with Summable asserted; reason: reindexing; convergence is concluded, never assumed
--   - encoding: entropies of infinite-dimensional states (real numbers in the paper) → DepolGaussian.vnEntropy ∈ [0, ∞] with finiteness (≠ ⊤) concluded and .toReal taken; reason: the conclusion asserts finiteness, so toReal carries no junk value
--   - reading: ρ = (id ⊗ E_c)(ψ) for the optimal input of Theorem 5 → ψ = Φ_d, the maximally entangled purification of π_A; reason: the paper evaluates Theorem 5 at the maximally mixed input (p. 30, covariance and conjugate degradability)
--   - encoding: Theorem 5 applied to the Unruh channel → the capacity identity stated directly for the countable-output Unruh channel; reason: the Lean Theorem 5 is finite-dimensional; (92) is stated at full strength for the actual channel
--   - encoding: capacity = supremum of achievable rates, codes with ⌊nQ⌋ qubits → sSup in EReal of the real achievable rates, ⌊nQ⌋ as Nat.floor (every rate ≤ 0 is achieved by the trivial 0-qubit code); reason: Lean convention; the set is nonempty and the value is the same; EReal avoids the junk value of a real sSup
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Eq. (92), p. 33

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Eq. (92)** (arXiv:1007.0997v3, p. 33). For `d ≥ 2` and `0 ≤ z < 1`, the private quantum
capacity of the wiretap channel whose Alice–Bob channel is the identity on the `d`-rail input `ℂ^d`
and whose Alice–Eve channel is the qudit Unruh channel is `Q_p(id, E) = ½ I(A'; C)_ρ`, where
`ρ = (id ⊗ E_c)(Φ_d)` (`Φ_d` purifies `π_A`; all entropies finite), and
`½ I(A'; C)_ρ = ½(log₂ d + H(C)_ρ − H(A)_ρ) = ½(log₂ d − T_{d,z} ∑_{k≥1} C(d+k−1,k) k z^{k−1} log₂((d+k−1)/k))`. -/
theorem eq_92 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    DepolGaussian.vnEntropy (ptraceRightInf (rhoA'C d z)) ≠ ⊤ ∧
    DepolGaussian.vnEntropy (ZeroCapacityChannels.ptraceLeft (rhoA'C d z)) ≠ ⊤ ∧
    DepolGaussian.vnEntropy (rhoA'C d z) ≠ ⊤ ∧
    DepolGaussian.vnEntropy (rhoA d z) ≠ ⊤ ∧ DepolGaussian.vnEntropy (rhoC d z) ≠ ⊤ ∧
    Summable (unruhTerm d z) ∧
    privateQuantumCapacity (idFam (Fin d)) (unruhFam d z) =
      (((1 / 2 : ℝ) * mutualInfoInf (rhoA'C d z) : ℝ) : EReal) ∧
    (1 / 2 : ℝ) * mutualInfoInf (rhoA'C d z) =
      (1 / 2 : ℝ) * (Real.logb 2 d + (DepolGaussian.vnEntropy (rhoC d z)).toReal -
        (DepolGaussian.vnEntropy (rhoA d z)).toReal) ∧
    (1 / 2 : ℝ) * (Real.logb 2 d + (DepolGaussian.vnEntropy (rhoC d z)).toReal -
        (DepolGaussian.vnEntropy (rhoA d z)).toReal) =
      (1 / 2 : ℝ) * (Real.logb 2 d - Tdz d z * ∑' k, unruhTerm d z k) := by sorry

end BHPRindler
