-- Prove2me | Theorems.hex_03.hex_75.Thm_InfoPotentialQIC_sqrt_n_lower_bound
-- name    : InfoPotentialQIC.sqrt_n_lower_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:06.001129+00:00
-- url     : https://prove2.me/theorems/0375570f-efc3-5425-8196-d2b24ea23d1e
-- title:
--   Section 1.1 — the unrestricted-interaction $\Omega(\sqrt n)$ lower bound for set disjointness
-- statement:
--   There is a universal constant $c>0$ such that for every integer $n\ge1$, every quantum protocol computing $\mathrm{DISJ}_n$ with worst-case error at most $1/3$, with any number of messages, communicates at least $c\sqrt n$ qubits. (The paper states that its $\Omega(n/r)$ bound "immediately implies the tight $\Omega(\sqrt n)$ lower bound for unrestricted interaction".)
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - encoding: 'the tight Ω(√n) lower bound for unrestricted interaction' → ∃ c > 0, ∀ n ≥ 1, every valid pure protocol computing DISJ_n with worst-case error ≤ 1/3 has QCC ≥ c√n; reason: the Ω-statement with its universal constant made explicit and quantified first
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Section 1.1, p. 4

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Section 1.1, p. 4: the `Ω(n/r)` bound "immediately implies
the tight `Ω(√n)` lower bound for unrestricted interaction": every quantum protocol computing
`DISJ_n` with worst-case error at most `1/3`, with any number of messages, communicates at least
`Ω(√n)` qubits. -/
theorem sqrt_n_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n → ∀ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid →
        P.ComputesWithin (DISJ n) (1 / 3) → c * Real.sqrt n ≤ (P.QCC : ℝ) := by sorry

end InfoPotentialQIC
