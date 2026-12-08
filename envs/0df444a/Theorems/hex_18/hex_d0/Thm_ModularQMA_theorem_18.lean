-- Prove2me | Theorems.hex_18.hex_d0.Thm_ModularQMA_theorem_18
-- name    : ModularQMA.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:54.021167+00:00
-- url     : https://prove2.me/theorems/18d0f115-fade-586b-b664-3f6c81301842
-- title:
--   Theorem 18: communication compression for QPT-prover/PPT-verifier protocols, and with OSP a classical compressed verifier (corrected: AoKs complete)
-- statement:
--   Assume succinct collision-resistant commitments (an efficient compressing collision-resistant hash family) and state-preserving succinct AoKs (Definition 11). Then there are an absolute constant $C$ and a fixed polynomial $p$ such that every $r$-round protocol between a QPT prover $P(1^\lambda,\chi)$ and a PPT verifier $V(1^\lambda,\chi)$ in the normal form of §5.4 (verifier output $z\in Z\cup\{\bot\}$) has a compressed protocol $\langle\tilde P(1^\lambda,\chi,\varepsilon),\tilde V(1^\lambda,\chi,\varepsilon)\rangle$ with: completeness — for every $\chi$ and $\varepsilon=1/\mathrm{poly}(\lambda)$ the output distributions are $\mathrm{negl}(\lambda)$-close in total variation; soundness — for every $\chi$, $\varepsilon$ and QPT adversary $\tilde A$ against $\tilde V$ there is a QPT adversary $A$ against $V$ such that every QPT distinguisher of the verifier's output has advantage $\le C\varepsilon+\mathrm{negl}(\lambda)$; efficiency — communication $\le r\,p(\lambda+1/\varepsilon)$, verifier run-time $\le r(|\mathrm{desc}|+1)p(\lambda+1/\varepsilon)$ for the description of the honest computations determined by $\chi$, and $\tilde P$ QPT. Moreover, additionally assuming OSP, there is such a compressed protocol whose verifier is completely classical.
--
--   Differences from the source:
--   - correction: Definition 11 (state-preserving AoK) with succinctness and extraction only → Definition 11 also requires completeness: the honest prover with a valid witness is accepted with probability 1 − negl(λ); reason: an argument of knowledge is complete; as printed, a verifier that always rejects satisfies Definition 11 (counterexample), and the compiler (p. 34) needs honest AoK runs to accept
--   - reading: an interactive protocol with public input χ that "completely determines the set of honest computations" → a normal-form protocol (§5.4: seed, messages f_i(s, m_1, …, m_i), output f_r) whose honest computations are Boolean circuits of polynomial description size, with a QPT honest prover; reason: p. 33: the normal form is without loss of generality
--   - reading: verifier run-time ≤ r·|χ|·p(λ, 1/ε) → the compressed verifier is run by one machine on (1^λ, 1/ε, desc) and its time is ≤ r·(|desc| + 1)·p(λ + 1/ε), desc the description of the honest computations determined by χ; reason: |χ| stands for the description of the honest computations it determines (Definition 19 measures |f| by description size)
--   - encoding: a fixed bivariate polynomial p(λ, 1/ε) → a fixed univariate polynomial evaluated at λ + 1/ε; reason: each bounds the other up to a fixed polynomial
--   - reading: soundness ≤ O(ε) → ≤ C·ε(λ) + negl(λ), one absolute constant C fixed before the protocol, the negligible function per adversary and distinguisher; reason: O(ε) is asymptotic; for ε = 1/poly the two readings are equivalent
--   - reading: D_λ(⟨A_λ, V⟩) → the distinguisher receives the verifier's output z ∈ Z ∪ {⊥}; reason: the comparison of the verifier's output distribution, as on p. 18
--   - reading: succinct collision-resistant commitments (Section 3.3) → an efficient compressing (ℓ(λ) > λ) hash family satisfying Definition 7; reason: Remark 10
--   - reading: assuming OSP (Definition 12) → an OSP protocol exists: PPT sender, QPT receiver, correctness as the expected squared norm E‖Π_b|s⟩|ψ⟩‖² = 1 − negl(λ), security against every QPT receiver with a final QPT measurement; reason: for t ∈ [0,1], 1 − t ≤ 1 − t² ≤ 2(1 − t), so the squared and unsquared expectations are equivalent
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: a verifier that sends claw states (the first part) → the compressed verifier may send quantum messages prepared by circuits from |0⟩; their sizes count in its running time; reason: p. 35: the verifier is classical except for the claw states
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 18, p. 17

import Mathlib
import Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 18** (p. 17, communication compression). Assuming succinct collision-resistant
commitments (§3.3) and state-preserving succinct AoKs (Definition 11), there are an absolute
constant `C` and a fixed polynomial `p` such that every `r`-round protocol between a QPT
prover and a PPT verifier (in the normal form of §5.4) has a compressed protocol with
completeness (output TV distance `negl(λ)`), soundness (every QPT adversary against the compressed
verifier is simulated by a QPT adversary against the original one up to `C·ε + negl(λ)` on the
verifier's output) and efficiency (communication `≤ r·p(λ + 1/ε)`, verifier run-time
`≤ r·(|χ| + 1)·p(λ + 1/ε)`); moreover, additionally assuming OSP (Definition 12), there is such a
compressed protocol whose verifier is completely classical. -/
theorem theorem_18 :
    (SuccinctCRExists → (∃ Sch : AoKScheme, Sch.IsStatePreservingAoK) →
      CompressionExists false) ∧
    (SuccinctCRExists → (∃ Sch : AoKScheme, Sch.IsStatePreservingAoK) → OSPExists →
      CompressionExists true) := by sorry

end ModularQMA
