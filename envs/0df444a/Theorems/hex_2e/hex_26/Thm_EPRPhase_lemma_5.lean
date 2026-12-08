-- Prove2me | Theorems.hex_2e.hex_26.Thm_EPRPhase_lemma_5
-- name    : EPRPhase.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:53.245725+00:00
-- url     : https://prove2.me/theorems/2e264903-280e-5c04-a2bc-4beccfccc90b
-- title:
--   Lemma 5 — edge-replacing gadget: $\{aXX+bYY-ZZ\}$ simulates $\{K_1,K_2,K_3\}$ with $a'=\frac{a^2(a-b)}{1-b}$, $b'=\frac{b^2(a-b)}{a+1}$
-- statement:
--   Lemma 5. For real (polynomial-time computable) $a,b$ with $a>b\ge-1$ and $b<1$, the $\{aXX+bYY-ZZ\}^+$-Hamiltonian can simulate the $\{K_1,K_2,K_3\}^+$-Hamiltonian to inverse polynomial error, where $K_1=aXX+bYY-ZZ$, $K_2=a'XX-b'YY-ZZ$, $K_3=-a'XX-b'YY-ZZ$, $a'=a^2(a-b)/(1-b)$ and $b'=b^2(a-b)/(a+1)$.
--
--   Differences from the source:
--   - reading: "can simulate … to inverse polynomial error" (Definition 2 with §§2.1–2.3) → SimulatesInvPoly: for every target exponent c and error exponent p, a polynomial-time map to S⁺-instances with weights ≤ (n′+1)^{c′}, a rescaling (n+1)^{−c′} ≤ λ ≤ (n+1)^{c′} and shift |μ| ≤ (n+1)^{c′}, and error ((n+1)^{−p}, (n+1)^{−p}) for some isometry E; reason: the paper defines simulation of single Hamiltonians and uses it as a uniform polynomial-time reduction with ε, η = O(1/poly(n)), rescaling by a polynomial factor and identity shifts by a polynomial multiple (§2.3, p. 11; p. 15)
--   - reading: "the subspace formed by the N lowest energy eigenvectors of H_sim" → an H_sim-invariant N-dimensional subspace with no unit vector of higher energy than a unit vector orthogonal to it; reason: ambiguous when the N-th and (N+1)-th eigenvalues coincide; this admits any such spectral subspace
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the simulator weights are computed from them
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Lemma 5, p. 13

import Mathlib
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
import Definitions.hex_75.hex_38.Def_EPRPhase_Complexity
import Definitions.hex_0d.hex_da.Def_EPRPhase_Simulation

namespace EPRPhase

/-- Lemma 5 (arXiv:2604.13026v1, Lemma 5, p. 13). The `{aXX + bYY − ZZ}⁺`-Hamiltonian with
`a > b ≥ −1` and `b < 1` can simulate the `{K₁, K₂, K₃}⁺`-Hamiltonian to inverse polynomial error,
where `K₁ = aXX + bYY − ZZ`, `K₂ = a′XX − b′YY − ZZ`, `K₃ = −a′XX − b′YY − ZZ`,
`a′ = a²(a − b)/(1 − b)`, `b′ = b²(a − b)/(a + 1)`.

**Formalization Note** "`S` can simulate `T` to inverse polynomial error" is `SimulatesInvPoly S T`
(Definition 2, p. 10, with §§2.1–2.3, pp. 10–11): for every weight exponent of the target and every
error exponent `p`, a polynomial-time map sends each `T⁺`-Hamiltonian on `n` qubits to an
`S⁺`-Hamiltonian with polynomially bounded weights, a rescaling `λ > 0` and an identity shift `μ`, such
that `(λ⁻¹(H_sim − μI), E)` simulates it with error `((n+1)^{−p}, (n+1)^{−p})` for an isometry `E`.
`pauliTerm a b c = aXX + bYY + cZZ`. The real constants are assumed polynomial-time computable
(`RealPolyTime`): the paper never says how they are given, and the simulator's weights are computed
from them. The denominators `1 − b` and `a + 1` are positive on the stated
region. -/
theorem lemma_5 (a b : ℝ) (hab : b < a) (hb : -1 ≤ b) (hb1 : b < 1)
    (ha' : RealPolyTime a) (hb' : RealPolyTime b) :
    SimulatesInvPoly [twoLocal (pauliTerm a b (-1))]
      [twoLocal (pauliTerm a b (-1)),
        twoLocal (pauliTerm (a ^ 2 * (a - b) / (1 - b)) (-(b ^ 2 * (a - b) / (a + 1))) (-1)),
        twoLocal (pauliTerm (-(a ^ 2 * (a - b) / (1 - b))) (-(b ^ 2 * (a - b) / (a + 1))) (-1))] := by sorry

end EPRPhase
