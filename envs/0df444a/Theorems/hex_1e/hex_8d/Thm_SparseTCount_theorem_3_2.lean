-- Prove2me | Theorems.hex_1e.hex_8d.Thm_SparseTCount_theorem_3_2
-- name    : SparseTCount.theorem_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:05.002495+00:00
-- url     : https://prove2.me/theorems/1e8d0dfb-0ce8-5358-837b-742885bcb659
-- title:
--   Theorem 3.2 — exact sparse QROM with $O(n+\min\{s,\sqrt{s(m+\log(2^{n+1}/s))}\})$ T gates
-- statement:
--   There are absolute constants $C>0$ and $k$ with the following two properties.
--
--   1. **Circuit.** For every set $S\subseteq\{0,1\}^n$ of size $s\ge2$ and every data vector $d$ with support $S$ and message length $m$, the sparse QROM $O_d$ (correct on all $2^n$ addresses) has an exact unitary Clifford+T implementation $W|x\rangle|0^m\rangle|0^a\rangle=|x\rangle|d_x\rangle|0^a\rangle$ with
--   $$\text{T count}\le C\Big(n+\min\Big\{s,\sqrt{s\big(m+\log_2(2^{n+1}/s)\big)}\Big\}\Big)$$
--   and $a\le C\big(n+m+\min\{s,\sqrt{s(m+\log_2(2^{n+1}/s))}\}\big)$ ancillas.
--   2. **Preprocessing.** For every $0<\delta<1$ the randomized selection of the full-rank multilevel hashes ($m_i=\min\{n,\lceil\log_2(2s_i)\rceil\}$) fails with probability at most $\delta$, and every run uses at most $C(n+s+\log_2(1/\delta)+1)^k$ elementary bit operations (polynomial time).
--
--   Together with Theorem 5.3 this gives the optimal T count of exact sparse QROM.
--
--   Differences from the source:
--   - reading: 'with failure probability at most δ in classical preprocessing, we can construct an exact unitary implementation …' → two clauses: (i) the exact unitary implementation exists for every support S and data d; (ii) the hash-selection procedure fails with probability ≤ δ within the stated time; reason: the circuit of (i) is Algorithm 3.2 built on any hash sequence the procedure accepts (Proposition 3.3 and the cost analysis use only the acceptance condition)
--   - reading: 'The classical preprocessing takes polynomial time' with failure probability at most δ → the randomized full-rank hash selection (first m_i rows of a uniformly random full-rank M × n matrix, M = min{n, ⌈log₂(2s)⌉}) fails with probability ≤ δ and uses ≤ C (n + s + log₂(1/δ) + 1)^k bit operations of its checks; reason: the paper gives no machine model; the randomized selection is the only probabilistic step and the stage whose failure probability δ is stated (p. 21); the deterministic steps (completions g_i, data-word compression, table filling) are Gaussian elimination and table writes whose cost the paper does not quantify and which are not cost-modelled here
--   - encoding: h_i the identity when m_i = n → a uniformly random invertible n × n matrix when m_i = n; reason: both are injective and resolve every remaining element; the cost bound is unaffected
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 3.2, p. 19

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
import Definitions.hex_eb.hex_82.Def_SparseTCount_MultilevelHash

namespace SparseTCount

open QAlgorithms

open Classical in
/-- Theorem 3.2 (arXiv:2607.28260v2, p. 19), with absolute constants `C` and `k`.
(i) For every set `S ⊆ {0,1}^n` of size `s ≥ 2` and every data vector `d` with support `S` and
message length `m`, the sparse QROM `O_d` (all `2^n` addresses) has an exact unitary Clifford+T
implementation with T count `≤ C (n + min{s, √(s(m + log₂(2^{n+1}/s)))})` and
`≤ C (n + m + min{s, √(s(m + log₂(2^{n+1}/s)))})` ancillas.
(ii) For every `0 < δ < 1`, the randomized classical selection of the full-rank hashes
(`m_i = min{n, ⌈log₂(2 s_i)⌉}`) fails with probability at most `δ` and on every run uses at most
`C (n + s + log₂(1/δ) + 1)^k` elementary operations (polynomial time). -/
theorem theorem_3_2 :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      (∀ (n m : ℕ) (S : Finset (Qubits n)) (d : DataVec n m), supp d = S → 2 ≤ S.card →
        ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d Set.univ ∧
          (tCount W : ℝ) ≤ C * (n + min (S.card : ℝ)
            (Real.sqrt (S.card * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / S.card))))) ∧
          (a : ℝ) ≤ C * (n + m + min (S.card : ℝ)
            (Real.sqrt (S.card * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / S.card)))))) ∧
      (∀ (n : ℕ) (S : Finset (Qubits n)), 2 ≤ S.card → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ Lmax K : ℕ,
          ((Finset.univ.filter fun ω : Fin Lmax → Fin K →
                {A : Matrix (Fin (min n (Nat.clog 2 (2 * S.card)))) (Fin n) (ZMod 2) //
                  A.rank = min n (Nat.clog 2 (2 * S.card))} =>
              (runThm32 S ω).1 = false).card : ℝ) ≤
            δ * Fintype.card (Fin Lmax → Fin K →
                {A : Matrix (Fin (min n (Nat.clog 2 (2 * S.card)))) (Fin n) (ZMod 2) //
                  A.rank = min n (Nat.clog 2 (2 * S.card))}) ∧
          ∀ ω : Fin Lmax → Fin K →
              {A : Matrix (Fin (min n (Nat.clog 2 (2 * S.card)))) (Fin n) (ZMod 2) //
                A.rank = min n (Nat.clog 2 (2 * S.card))},
            ((runThm32 S ω).2 : ℝ) ≤ C * ((n : ℝ) + S.card + Real.logb 2 (1 / δ) + 1) ^ k) := by sorry

end SparseTCount
