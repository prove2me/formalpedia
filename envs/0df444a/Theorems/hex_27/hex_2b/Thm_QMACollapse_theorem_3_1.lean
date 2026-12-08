-- Prove2me | Theorems.hex_27.hex_2b.Thm_QMACollapse_theorem_3_1
-- name    : QMACollapse.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:01.311549+00:00
-- url     : https://prove2.me/theorems/272b7031-f772-564a-9be9-ba09fb971329
-- title:
--   Theorem 3.1: the claw-state generation protocol is weakly claw-hard: success probability at most 1/4 + negl(λ)
-- statement:
--   Run the protocol of §3.1 ($n=\lambda$, $T=\mathrm{poly}(\lambda)$ a power of 2, a pseudorandom function $f$, Definition 2.3). After the server sends $d$, the client samples $t^*\sim\{0,1\}^{\log T}$ and sends $t^*$ and $\{y_{t,0},y_{t,1}\}_{t\ne t^*}$; the server replies $(y_0^*,y_1^*)$ and wins if $(y_0^*,y_1^*)=(y_{t^*,0},y_{t^*,1})$ and $d$ passes the client's checks. For every QPT server there is a negligible $\mu$ such that its success probability is at most $1/4+\mu(\lambda)$.
--
--   Differences from the source:
--   - generalization: assuming quantum-secure one-way functions (the protocol uses a PRF built from them [Zha12]) → for every efficient keyed function f satisfying Definition 2.3, the protocol instantiated with f; reason: the proof uses only Definition 2.3; [Zha12] gives such an f from any quantum-secure OWF, which recovers the printed statement
--   - encoding: an arbitrary QPT server with auxiliary state → a stage server: the client's quantum message on its first wires, a workspace in an arbitrary unit pure state, each stage loading the client's classical message by X gates, applying a circuit and measuring its reply; reason: the proof of Theorem 3.1 (p. 11) takes the auxiliary state pure; mixed advice is purified at polynomial cost
--   - encoding: T = poly(λ) a power of 2, log T → T = 2^τ(λ) with 2^τ polynomially bounded; reason: same instances
--   - reading: Assuming n = Ω(λ) (§3.2 preamble); §3.1 sets n = λ → n = λ; reason: the protocol of §3.1, which the theorem runs, sets n = λ
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Theorem 3.1, p. 11

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Theorem 3.1** (p. 11). Run the client-server protocol of §3.1 (`n = λ`, `T = 2^τ = poly(λ)`,
pseudorandom function `f`, Definition 2.3, obtained from quantum-secure one-way functions
[Zha12]); after the server sends `d`, the client samples `t* ∈ {0,1}^{log T}` and sends `t*` and
`{y_{t,0}, y_{t,1}}_{t≠t*}`; the server wins if it replies `(y_{t*,0}, y_{t*,1})` and `d` passes the
checks. For every QPT server there is a negligible `μ` such that its success probability is at most
`1/4 + μ(λ)`. -/
theorem theorem_3_1 (τ : ℕ → ℕ) (hT : PolyBound fun lam => 2 ^ τ lam)
    (f : KeyedFn τ fun lam => lam + lam) (hf : IsPRF f)
    (S : (lam : ℕ) → StageServer (msgLen lam (τ lam) lam) 2) (hS : IsQPTStageServer S) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, weakClawSucc (f lam) (S lam) ≤ 1 / 4 + μ lam := by sorry

end QMACollapse
