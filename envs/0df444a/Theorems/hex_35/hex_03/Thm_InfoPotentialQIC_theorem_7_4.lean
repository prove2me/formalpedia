-- Prove2me | Theorems.hex_35.hex_03.Thm_InfoPotentialQIC_theorem_7_4
-- name    : InfoPotentialQIC.theorem_7_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:14.046351+00:00
-- url     : https://prove2.me/theorems/350369aa-392b-5a2c-85c1-4de88f0e997f
-- title:
--   Theorem 7.4 — direct sum: $\mathrm{QCC}_r(\mathrm{DISJ}_n^{\times k},1/3)=\Omega(kn/r)$
-- statement:
--   There is a universal constant $c>0$ such that for all integers $n,k,r\ge1$,
--   $$\mathrm{QCC}_r(\mathrm{DISJ}_n^{\times k},1/3)\ge c\,\frac{kn}r,$$
--   where $\mathrm{QCC}_r(\mathrm{DISJ}_n^{\times k},1/3)$ is the least communication of a protocol with at most $r$ messages in total, prior entanglement allowed, whose $j$-th output $Z_j$ differs from $\mathrm{DISJ}_n(x(j),y(j))$ with probability at most $1/3$ for every joint input and every $j$ (errors may be correlated).
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - encoding: QCC_r(DISJ_n^{×k}, 1/3), a minimum → `sInf` of the set of natural numbers QCC(Π) over the admissible protocols; reason: the set is nonempty (Alice sends all k inputs in one message)
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 7.4, p. 24

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 7.4, p. 24. There is a universal `c > 0` such that
for all integers `n, k, r ≥ 1`, `QCC_r(DISJ_n^{×k}, 1/3) = Ω(kn/r)`: every protocol with at most
`r` messages in total whose every output `Z_j` is wrong with probability at most `1/3` on every
joint input communicates at least `c k n / r` qubits. -/
theorem theorem_7_4 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n k r : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ r →
        c * k * n / r ≤ (QCCrKfold (DISJ n) k r (1 / 3) : ℝ) := by sorry

end InfoPotentialQIC
