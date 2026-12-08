-- Prove2me | Theorems.hex_15.hex_38.Thm_InfoPotentialQIC_theorem_7_2
-- name    : InfoPotentialQIC.theorem_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:05.321737+00:00
-- url     : https://prove2.me/theorems/15384b58-c18f-5af5-8b1a-e206f2a8de21
-- title:
--   Theorem 7.2 — $\mathrm{QCC}_r(\mathrm{DISJ}_n,1/3)=\Omega(n/r)$
-- statement:
--   There is a constant $c>0$, independent of $n$ and $r$, such that for all integers $n,r\ge1$,
--   $$\mathrm{QCC}_r(\mathrm{DISJ}_n,1/3)\ge c\,\frac nr .$$
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - encoding: QCC_r(DISJ_n, 1/3) = inf over P_r(DISJ_n, 1/3) → `sInf` of the set of natural numbers QCC(Π) over valid pure protocols with at most r messages and worst-case error ≤ 1/3; reason: the set is nonempty (Alice sends x in one n-qubit message), so `sInf` is its minimum
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 7.2, p. 24

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 7.2, p. 24. For all integers `n, r ≥ 1`,
`QCC_r(DISJ_n, 1/3) = Ω(n/r)`, with constants independent of `n` and `r`. -/
theorem theorem_7_2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → c * n / r ≤ (QCCr (DISJ n) r (1 / 3) : ℝ) := by sorry

end InfoPotentialQIC
