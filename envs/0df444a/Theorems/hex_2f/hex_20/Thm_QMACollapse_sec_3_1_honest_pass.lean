-- Prove2me | Theorems.hex_2f.hex_20.Thm_QMACollapse_sec_3_1_honest_pass
-- name    : QMACollapse.sec_3_1_honest_pass
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:43.398574+00:00
-- url     : https://prove2.me/theorems/2f2046cc-c09e-522e-93ca-97c099971042
-- title:
--   Section 3.1: the honest server passes except with probability at most (log T)·2^{−n}; Pr[d⁽¹⁾_i = 0] = 2^{−n}
-- statement:
--   In the protocol of §3.1, for every choice $X=(k,\{x_{i,b}\},\{k_{i,b}\})$ of the client's randomness, the honest server, which measures its first registers $\otimes_{i}(|0,x_{i,0},k_{i,0}\rangle+|1,x_{i,1},k_{i,1}\rangle)/\sqrt2$ in the Hadamard basis to obtain $d$, passes the client's checks with probability at least $1-(\log T)2^{-n}$; moreover for every $i$ the probability that $d^{(1)}_i=0$ is exactly $2^{-n}$.
--
--   Differences from the source:
--   - encoding: the honest server's measurement in step (v) → the Hadamard-basis outcome distribution of the first registers after step (iv), ⊗_i (|0,x_{i,0},k_{i,0}⟩ + |1,x_{i,1},k_{i,1}⟩)/√2; reason: after step (iv) these registers are in tensor product with the claws, so this is the distribution of d
--   - generalization: n = λ (§3.1) → every n, λ and τ = log T; reason: the computation does not use n = λ; n = λ is a special case
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §3.1, p. 11 ("Moreover, it is easy to see that an honest server passes ...")

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Section 3.1, honest server** (p. 11): an honest server passes the client's checks except with
probability at most `(log T) 2^{−n}`, since the probability that `d⁽¹⁾_i = 0` is exactly `2^{−n}`.
The honest server measures its first registers, `⊗_i (|0, x_{i,0}, k_{i,0}⟩ + |1, x_{i,1}, k_{i,1}⟩)/√2`
after step (iv), in the Hadamard basis; this holds for every choice `X` of the client's randomness. -/
theorem sec_3_1_honest_pass (lam τ n : ℕ) (X : ClawRand lam τ n) :
    1 - (τ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ honestPassProb X ∧
      ∀ i : Fin τ, ∑ d : Basis (τ * blockLen lam n),
        (if (dParts d i).2.1 = zeroBasis n then hadamardProb (honestFirst X) d else 0) =
          (2 : ℝ) ^ (-(n : ℤ)) := by sorry

end QMACollapse
