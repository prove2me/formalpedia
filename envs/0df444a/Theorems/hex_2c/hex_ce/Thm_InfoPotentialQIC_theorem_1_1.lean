-- Prove2me | Theorems.hex_2c.hex_ce.Thm_InfoPotentialQIC_theorem_1_1
-- name    : InfoPotentialQIC.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:04.89292+00:00
-- url     : https://prove2.me/theorems/2cce89f5-59a3-5946-9202-c87226ecf037
-- title:
--   Theorem 1.1 — $\mathrm{QIC}(\Pi,\mu_0)=\Omega(1/r)$ for every $r$-message AND protocol
-- statement:
--   There is a universal constant $c>0$ such that for every integer $r\ge1$, every quantum communication protocol $\Pi$ that computes AND using at most $r$ messages with worst-case error at most $1/3$ (on all four inputs) satisfies
--   $$\mathrm{QIC}(\Pi,\mu_0)\ge\frac cr,$$
--   where $\mu_0$ is uniform on $\{00,01,10\}$. The bound holds with arbitrary prior entanglement and finite-dimensional private workspaces; $\Pi$ is any pure protocol (not necessarily safe), either party may send first, and $c$ does not depend on $r$, on the protocol or on its workspaces.
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 1.1, p. 4

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 1.1, p. 4. For every integer `r ≥ 1`, every quantum
communication protocol `Π` that computes AND using at most `r` messages with worst-case error at most
`1/3` satisfies `QIC(Π, μ₀) ≥ Ω(1/r)`; the bound holds with arbitrary prior entanglement and
finite-dimensional private workspaces. The constant `c` is universal (chosen before `r`, the
protocol, its workspaces and its initial state). -/
theorem theorem_1_1 :
    ∃ c : ℝ, 0 < c ∧
      ∀ r : ℕ, 1 ≤ r → ∀ P : PureProtocol Bool Bool Bool, P.IsValid → P.numMessages ≤ r →
        P.ComputesWithin AND (1 / 3) → c / r ≤ P.QIC mu0 := by sorry

end InfoPotentialQIC
