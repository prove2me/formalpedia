-- Prove2me | Theorems.hex_44.hex_44.Thm_SparseTCount_theorem_3_1
-- name    : SparseTCount.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:35.355428+00:00
-- url     : https://prove2.me/theorems/4444b5f5-b18e-53fa-9246-505da418a7ff
-- title:
--   Theorem 3.1 — promised sparse QROM with $O(\min\{s,\sqrt{sm}\})$ T gates (corrected: time bound with $1+\log$)
-- statement:
--   There is an absolute constant $C>0$ with the following two properties.
--
--   1. **Circuit.** For every set $S\subseteq\{0,1\}^n$ of size $s\ge2$ and every data vector $d$ with support $S$ and message length $m$, the promised sparse QROM $O^{\mathrm{prom}}_d$ has an exact unitary Clifford+T implementation, $W|x\rangle|0^m\rangle|0^a\rangle=|x\rangle|d_x\rangle|0^a\rangle$ for $x\in S$, with
--   $$\text{T count}\le C\min\{s,\sqrt{sm}\},\qquad a\le C\big(\min\{s,\sqrt{sm}\}+m+\log_2 s\big).$$
--   2. **Preprocessing.** For every $0<\delta<1$ the randomized selection of the multilevel hashes ($K$ uniformly random linear hashes per level with $m_i=\lceil\log_2(2s_i)\rceil$ output bits, keeping the first with $|S_{i+1}|\le3|S_i|/4$) fails with probability at most $\delta$, and every run uses at most
--   $$C\,s\,n\log_2 s\,\Big(1+\log_2\frac{\log_2 s}{\delta}\Big)$$
--   elementary bit operations.
--
--   Promised sparse QROM is the tool that erases compressed labels in sparse state preparation and in sparse block encoding.
--
--   Differences from the source:
--   - reading: 'with failure probability at most δ in classical preprocessing, we can construct an exact unitary implementation …' → two clauses: (i) the exact unitary implementation exists for every support S and data d; (ii) the hash-selection procedure fails with probability ≤ δ within the stated time; reason: the circuit of (i) is Algorithm 3.2 built on any hash sequence the procedure accepts (Proposition 3.3 and the cost analysis use only the acceptance condition)
--   - reading: 'with failure probability at most δ in classical preprocessing'; classical time → the randomized selection of the definition MultilevelHash: K i.i.d. uniformly random linear hashes per level (first m_i = ⌈log₂(2s_i)⌉ rows of a uniformly random M × n matrix), keep the first with |S_{i+1}| ≤ 3|S_i|/4; its failure probability is the fraction of sample sequences on which it fails, its time the number of bit operations of the checks (|S_i|·n·m_i per sample, p. 18); reason: the paper gives no machine model; this is the procedure and the per-sample cost O(s_i n log(2s_i)) of the proof, p. 18
--   - correction: 'The hashes can be selected classically in time O(sn log s log(log s/δ))' → the selection uses at most C·s·n·log₂ s·(1 + log₂(log₂ s/δ)) elementary operations on every run; reason: boundary convention: at s = 2 the printed bound is C·2n·log₂(1/δ) → 0 as δ → 1, while every run checks at least one hash on S (cost ≥ s·n·m_0 = 4n); the proof samples O(log(L/δ)) ≥ 1 hashes per level (p. 18), which the additive 1 records; for s ≥ 3 or δ bounded away from 1 the two bounds agree up to a constant (log₂(log₂ s/δ) ≥ 0 always)
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 3.1, p. 16

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
import Definitions.hex_eb.hex_82.Def_SparseTCount_MultilevelHash

namespace SparseTCount

open QAlgorithms

/-- Theorem 3.1 (arXiv:2607.28260v2, p. 16), with an absolute constant `C`.
(i) For every set `S ⊆ {0,1}^n` of size `s ≥ 2` and every data vector `d` with support `S` and
message length `m`, the promised sparse QROM `O^prom_d` has an exact unitary Clifford+T
implementation with T count `≤ C min{s, √(sm)}` and `≤ C (min{s, √(sm)} + m + log₂ s)` ancillas.
(ii) For every `0 < δ < 1`, the randomized classical selection of the hashes (`K` uniformly random
linear hashes per level, at most `Lmax` levels, `m_i = ⌈log₂(2 s_i)⌉`) fails with probability at
most `δ`, and on every run uses at most `C s n log₂ s (1 + log₂(log₂ s / δ))` elementary operations
(corrected: the printed `O(s n log s log(log s/δ))` with the additive `1`, see the description). -/
theorem theorem_3_1 :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n m : ℕ) (S : Finset (Qubits n)) (d : DataVec n m), supp d = S → 2 ≤ S.card →
        ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d ↑S ∧
          (tCount W : ℝ) ≤ C * min (S.card : ℝ) (Real.sqrt (S.card * m)) ∧
          (a : ℝ) ≤ C * (min (S.card : ℝ) (Real.sqrt (S.card * m)) + m + Real.logb 2 S.card)) ∧
      (∀ (n : ℕ) (S : Finset (Qubits n)), 2 ≤ S.card → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ Lmax K : ℕ,
          ((Finset.univ.filter fun ω : Fin Lmax → Fin K →
                Matrix (Fin (Nat.clog 2 (2 * S.card))) (Fin n) (ZMod 2) =>
              (runThm31 S ω).1 = false).card : ℝ) ≤
            δ * Fintype.card (Fin Lmax → Fin K →
                Matrix (Fin (Nat.clog 2 (2 * S.card))) (Fin n) (ZMod 2)) ∧
          ∀ ω : Fin Lmax → Fin K → Matrix (Fin (Nat.clog 2 (2 * S.card))) (Fin n) (ZMod 2),
            ((runThm31 S ω).2 : ℝ) ≤
              C * S.card * n * Real.logb 2 S.card *
                (1 + Real.logb 2 (Real.logb 2 S.card / δ))) := by sorry

end SparseTCount
