-- Prove2me | Theorems.hex_06.hex_fa.Thm_OracleDistill_lemma_42
-- name    : OracleDistill.lemma_42
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:05.094154+00:00
-- url     : https://prove2.me/theorems/06fa8e9f-9926-5aa7-ac88-2fe8b18541ad
-- title:
--   Lemma 42 — any quantum algorithm runs on distilled queries with T̃Q = 2TQ⌈…N^γ ln(12mTQ/δ)⌉
-- statement:
--   (Running a quantum algorithm on distilled queries; arXiv:2609.31596v1, Lemma 42, p. 92). Consider a Boolean oracle problem with `log₂ m = o(n)`, and a quantum algorithm that solves it with success probability `p^s_Q` using `T_Q` queries with finite exponent `q`. If the i.i.d.-depolarizing oracle has a constant per-qubit error rate `p` below the distillation threshold `p_th(γ, q)` of Eq. (34) for some constant `γ ∈ (0, 1)`, then for every constant `δ ∈ (0, p^s_Q)` and all sufficiently large `n` the problem can be solved with success probability `p^s_Q − δ` using `T̃_Q = 2T_Q⌈(16(3 − 2p_t)/(1 − 2p_t)²) N^γ ln(12mT_Q/δ)⌉`, `p_t = 2p/3` (G2), queries to this oracle. Encoded: `T_Q(n) ≥ 1`, `m(n) ≥ 1`, `p ≥ 0`; "success probability `p^s_Q − δ`" = at least that on every instance.
--
--   Differences from the source:
--   - encoding: a Boolean oracle problem, a quantum algorithm with T_Q queries and finite exponent q; success probability p^s_Q − δ → QueryAlg families; T_Q(n) ≥ 1; q = queryExp T_Q < ⊤ (EReal) and p_th(γ, q.toReal); 0 ≤ p; an algorithm with exactly T̃_Q queries succeeding with probability ≥ p^s_Q − δ on every instance; reason: query model of Sec. G 1; exactly T̃_Q queries (padding to the bound is free)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 42, p. 92

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 42** (Running a quantum algorithm on distilled queries; arXiv:2609.31596v1, Lemma 42,
p. 92). Consider a Boolean oracle problem with `log₂ m = o(n)`, and a quantum algorithm that solves it
with success probability `p^s_Q` using `T_Q` queries with finite exponent `q`. If the
i.i.d.-depolarizing oracle has a constant per-qubit error rate `p` below the distillation threshold
`p_th(γ, q)` of Eq. (34) for some constant `γ ∈ (0, 1)`, then for every constant `δ ∈ (0, p^s_Q)` and
all sufficiently large `n` the problem can be solved with success probability `p^s_Q − δ` using
`T̃_Q = 2T_Q⌈(16(3 − 2p_t)/(1 − 2p_t)²) N^γ ln(12mT_Q/δ)⌉`, `p_t = 2p/3` (G2), queries to this oracle.
Encoded: `T_Q(n) ≥ 1`, `m(n) ≥ 1`, `p ≥ 0`; "success probability `p^s_Q − δ`" = at least that on
every instance. -/
theorem lemma_42 (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (Y : ℕ → Type)
    [∀ n, Fintype (Y n)] (X : (n : ℕ) → Set (Bits n → Bits (m n)))
    (R : (n : ℕ) → (Bits n → Bits (m n)) → Y n → Prop) (psQ : ℝ) (TQ : ℕ → ℕ)
    (hTQ : ∀ n, 1 ≤ TQ n) (alg : (n : ℕ) → QueryAlg (Bits n × Bits (m n)) (Y n) (TQ n))
    (halg : ∀ n, (alg n).Solves (fun f => boolOracle f) (X n) (R n) psQ)
    (hq : queryExp TQ < ⊤) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : p < pth γ (queryExp TQ).toReal) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < psQ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ B : QueryAlg (Bits n × Bits (m n)) (Y n)
        (2 * TQ n * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 *
          (2 : ℝ) ^ ((n : ℝ) * γ) * Real.log (12 * (m n) * (TQ n) / δ))),
      B.Solves (fun f => iidDepolOracle p f) (X n) (R n) (psQ - δ) := by sorry

end OracleDistill
