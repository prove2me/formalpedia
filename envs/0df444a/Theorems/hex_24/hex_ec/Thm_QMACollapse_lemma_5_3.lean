-- Prove2me | Theorems.hex_24.hex_ec.Thm_QMACollapse_lemma_5_3
-- name    : QMACollapse.lemma_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:07.258615+00:00
-- url     : https://prove2.me/theorems/24ecd575-0f88-5023-98e0-182e7a19f555
-- title:
--   Lemma 5.3: security of the glued protocol: recovering (Y_{t*,0}, Y_{t*,1}) without abort has negligible probability
-- statement:
--   For every non-uniform QPT server and every $t^*=t^*(\lambda)\in\{0,1\}^{\log T}$, consider the experiment that runs the glued protocol ($\lambda$ sequential copies of §3.1 with $n=\lambda$, $T=\mathrm{poly}(\lambda)$ a power of 2, a pseudorandom function $f$, Definition 2.3), gives the server $\{Y_{t,0},Y_{t,1}\}_{t\ne t^*}$ after the client produces its output, and asks it to return $(Y_{t^*,0},Y_{t^*,1})$. The probability that the client does not abort and the server returns the correct pair is negligible.
--
--   Differences from the source:
--   - generalization: assuming quantum-secure one-way functions (the protocol uses a PRF built from them [Zha12]) → for every efficient keyed function f satisfying Definition 2.3, the protocol instantiated with f; reason: the proof uses only Definition 2.3; [Zha12] gives such an f from any quantum-secure OWF, which recovers the printed statement
--   - encoding: T = poly(λ) a power of 2, log T → T = 2^τ(λ) with 2^τ polynomially bounded; reason: same instances
--   - encoding: a non-uniform QPT server of the sequential protocol → a stage server whose first L·cLen qubits hold the copies' quantum messages, with the constraint that the stages of copy j do not touch the messages of later copies; reason: a message sent in copy i is not available before copy i
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 5.3, p. 20

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 5.3** (p. 20). For the glued protocol (`λ` sequential copies of §3.1 with `n = λ`,
`T = 2^τ = poly(λ)`, pseudorandom function `f`, Definition 2.3, obtained from quantum-secure
one-way functions [Zha12]), every non-uniform QPT server and every target sequence
`t* = t*(λ)`: in the experiment that runs the protocol, gives the server
`{Y_{t,0}, Y_{t,1}}_{t≠t*}` after the client's output and asks for `(Y_{t*,0}, Y_{t*,1})`, the
probability that the client does not abort and the server's answer is correct is negligible. -/
theorem lemma_5_3 (τ : ℕ → ℕ) (hT : PolyBound fun lam => 2 ^ τ lam)
    (f : KeyedFn τ fun lam => lam + lam) (hf : IsPRF f)
    (S : (lam : ℕ) → GluedServer lam (τ lam) lam lam)
    (hS : IsQPTStageServer fun lam => (S lam).srv) (ts : (lam : ℕ) → Basis (τ lam)) :
    Negligible fun lam => gluedSucc (f lam) (S lam) (ts lam) := by sorry

end QMACollapse
