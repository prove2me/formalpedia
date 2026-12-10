-- Prove2me | Theorems.hex_2c.hex_59.Thm_EisertEntQIT_SchmidtMeasure_corollary_2_25
-- name    : EisertEntQIT.SchmidtMeasure.corollary_2_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:49.146424+00:00
-- url     : https://prove2.me/theorems/2c59dce8-74ae-549d-94e7-7a1d5b05f21d
-- title:
--   Corollary 2.25 (corrected: $1-\lambda$, not $\lambda$) — on two qubits the weight of the inseparable part of the best separable approximation is an entanglement monotone
-- statement:
--   Let $\mathcal H=\mathbb C^2\otimes\mathbb C^2$ and let $\lambda(\sigma)$ be the weight of the separable contribution $\sigma_s$ in the best separable approximation $\sigma=\lambda(\sigma)\sigma_s+(1-\lambda(\sigma))\delta\sigma$ of a state $\sigma$. Then $1-\lambda$ is an entanglement monotone: (i) $1-\lambda(\sigma)\ge0$ for every state and $=0$ for every separable state; (ii) $1-\lambda$ is convex on states; (iii) for either party and every local generalized measurement of that party (outcome probabilities $p_i$, final states $\sigma_i$), $1-\lambda(\sigma)\ge\sum_ip_i(1-\lambda(\sigma_i))$.
--
--   Differences from the source:
--   - correction: λ is an entanglement monotone → 1 − λ is an entanglement monotone; reason: λ(σ) = 1 on every separable state, so λ violates condition (i) (E = 0 on separable states); Example 2.24 (p. 49) shows that on two qubits E_S equals the weight of the inseparable part, 1 − λ, which is what the corollary draws from Proposition 2.17
--   - reading: λ(σ), the weight in the best separable approximation (unique decomposition with λ maximal and δσ without product vectors in its range, Eq. (1.26)) → the maximal t ∈ [0,1] with σ = tσ_s + (1 − t)δ, σ_s separable, δ a state (supremum of that set); reason: the same number: the set is closed, so the supremum is attained, and at the maximal weight the remainder has no product vector in its range
--   - encoding: conditions (i)-(iii) of Section 2.2.1 for two parties → IsEntanglementMonotone for N = 2 parties, local measurements by either party; reason: the N-partite conditions (2.133)-(2.134) at N = 2 are the conditions of p. 21
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Corollary 2.25, p. 49

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_05.hex_f2.Def_EisertEntQIT_SchmidtMeasure_BestSepApprox

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Corollary 2.25** (p. 49), corrected. Let `H = ℂ² ⊗ ℂ²` and let `λ(σ)` be the weight of the
separable contribution of the best separable approximation `σ = λ(σ) σ_s + (1 − λ(σ)) δσ` of a
state `σ`. Then `1 − λ` (the weight of the inseparable part, which equals `E_S` on two qubits by
Example 2.24) is an entanglement monotone. (As printed, `λ` itself is called a monotone; but
`λ = 1` on separable states, contradicting condition (i).) -/
theorem corollary_2_25 :
    IsEntanglementMonotone (fun σ : Op TwoQubits => 1 - bsaWeight σ) := by sorry

end EisertEntQIT.SchmidtMeasure
