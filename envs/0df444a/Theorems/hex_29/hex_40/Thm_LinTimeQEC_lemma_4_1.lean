-- Prove2me | Theorems.hex_29.hex_40.Thm_LinTimeQEC_lemma_4_1
-- name    : LinTimeQEC.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:11.728224+00:00
-- url     : https://prove2.me/theorems/2940a7e9-82e7-5710-b546-9c8e60b59bc8
-- title:
--   Lemma 4.1 (p. 17): sequential decoding of Q_k from a Δ-fraction of Pauli errors; linear-time encoding and decoding
-- statement:
--   In the setting of Section 4.3, let $R^{(1)}_k$, $R^{(2)}_k$ ($k\ge1$) carry sequential (RAM) error-reduction algorithms of error reduction $\varepsilon^{(1)}$, $\varepsilon^{(2)}$ and reducible distance $\delta^{(1)}$, $\delta^{(2)}$, and let $Q_0$ have a decoding procedure correcting every Pauli error on at most $\delta_0N_0$ qubits. If $\varepsilon^{(2)}\le(1-r^{(1)})/r^{(1)}$ (29), then:
--
--   1. every $Q_k$ has a decoding procedure correcting every Pauli error on at most $\Delta N(Q_k)$ qubits, $\Delta=\min(\delta^{(1)}R/r^{(1)},\delta^{(2)}(1-R),\delta_0)$ (30);
--   2. if moreover there is $c$ with encoder gate counts $\le c\,N$ and algorithm RAM costs $\le c\,N$ for all $R^{(j)}_k$, then there is $C$ such that for all $k$, $Q_k$'s encoder has $\le Cn_k$ gates and $Q_k$ has a decoding procedure correcting every Pauli error on at most $\Delta N(Q_k)$ qubits with $\le Cn_k$ quantum gates and sequential classical cost $\le Cn_k$.
--
--   Differences from the source:
--   - reading: Pauli errors on the channel, faultless unencoding and decoding (code-capacity setting, pp. 2, 12, 14; Remark 4.2) → Pauli-frame semantics; a decoding procedure is a hybrid protocol (the encoder reversed, interleaved with X/Z measurements of check qubits, classical computation and Pauli corrections) and "corrects" means zero residual Pauli error on the message qubits after every Pauli error of weight ≤ the bound; reason: error discretisation (p. 12) reduces correction to Pauli errors; the paper’s decoders alternate quantum unencoding and classical error reduction (Remark 4.2)
--   - reading: linear-time quantum encoding/unencoding circuits and linear-time classical error-reduction algorithms; Q_k encoded and decoded in linear time → encoder gate count ≤ c·N and RAM cost (program length + time budget) ≤ c·N for every R⁽ʲ⁾_k; conclusion with one constant C for all k (unencoding = reversed encoder, same count); reason: the paper equates time with number of gates (p. 1); its sequential cost arguments are RAM arguments ([SS96, Lemma 9]); "linear" is uniform over the family (proof of Lemma 4.1, Eqs. (31)-(32))
--   - reading: Q_0 "so that Pauli errors on at most a δ0 fraction of the qubits can be corrected" → Q_0 has a hybrid decoding procedure (RAM classical steps) correcting every Pauli error on at most δ0·N_0 qubits; reason: equivalent for a fixed code: brute-force syndrome decoding after unencoding is such a procedure
--   - encoding: the family of Section 4.3 → LinTimeQEC.ConcatFamily (integral sizes, concatenation as qubit embeddings); reason: no instance changes
--   - encoding: number of quantum gates; depth → gate counts include single-qubit preparations, measurements and Pauli corrections; depth counts nonempty layers (classical depths of successive classical steps add up); reason: changes linear / logarithmic bounds only by constant factors
-- source:
--   arXiv:2603.04543v2, Lemma 4.1, p. 17

import Mathlib
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_4c.hex_94.Def_LinTimeQEC_Protocol
import Definitions.hex_38.hex_65.Def_LinTimeQEC_ErrorReduction
import Definitions.hex_e6.hex_a3.Def_LinTimeQEC_Concat

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 4.1** (arXiv:2603.04543v2, p. 17). In the setting of Section 4.3, let `R⁽¹⁾_k`,
`R⁽²⁾_k` be quantum error-reduction codes with sequential (RAM) error-reduction algorithms
`alg1 k`, `alg2 k` of error reduction `ε⁽¹⁾`, `ε⁽²⁾` and reducible distance `δ⁽¹⁾`, `δ⁽²⁾`, and
let `Q₀` be decodable from every Pauli error on at most `δ₀ N₀` qubits. If
`ε⁽²⁾ ≤ (1 − r⁽¹⁾)/r⁽¹⁾` (29), then

* every `Q_k` corrects Pauli errors on a `Δ`-fraction of its qubits,
  `Δ = min(δ⁽¹⁾ R / r⁽¹⁾, δ⁽²⁾(1 − R), δ₀)` (30), by a hybrid unencoding/decoding procedure;
* if moreover the `R⁽ʲ⁾_k` have encoders (hence unencoders) with a linear number of gates and
  linear-time error-reduction algorithms, then `Q_k` is encoded with `O(n_k)` gates and decoded
  from a `Δ`-fraction of Pauli errors with `O(n_k)` quantum gates and `O(n_k)` classical time,
  uniformly in `k`. -/
theorem lemma_4_1 (r1 r2 ε1 ε2 δ1 δ2 δ0 : ℝ) (n0 : ℕ) (n : ℕ → ℕ)
    (Q R1 R2 : ℕ → EncodedCode) (alg1 alg2 : ℕ → RAMProc)
    (hfam : ConcatFamily r1 r2 n0 n Q R1 R2)
    (hR1 : ∀ k, 1 ≤ k → ReducesErrors RAMModel (R1 k) (alg1 k) ε1 δ1)
    (hR2 : ∀ k, 1 ≤ k → ReducesErrors RAMModel (R2 k) (alg2 k) ε2 δ2)
    (dec0 : Protocol (Q 0).N RAMModel.Prog)
    (hdec0 : CorrectsUpTo RAMModel (Q 0) dec0 (δ0 * (Q 0).N))
    (h29 : ε2 ≤ (1 - r1) / r1) :
    (∀ k, ∃ dec : Protocol (Q k).N RAMModel.Prog,
        CorrectsUpTo RAMModel (Q k) dec (concatFraction r1 r2 δ1 δ2 δ0 * (Q k).N)) ∧
    ((∃ c : ℝ, ∀ k, 1 ≤ k →
        ((R1 k).encGates : ℝ) ≤ c * (R1 k).N ∧ ((R2 k).encGates : ℝ) ≤ c * (R2 k).N ∧
        ((alg1 k).cost : ℝ) ≤ c * (R1 k).N ∧ ((alg2 k).cost : ℝ) ≤ c * (R2 k).N) →
      ∃ C : ℝ, ∀ k, ((Q k).encGates : ℝ) ≤ C * n k ∧
        ∃ dec : Protocol (Q k).N RAMModel.Prog,
          CorrectsUpTo RAMModel (Q k) dec (concatFraction r1 r2 δ1 δ2 δ0 * (Q k).N) ∧
          (dec.qGates : ℝ) ≤ C * n k ∧ (Protocol.seqCost dec : ℝ) ≤ C * n k) := by sorry

end LinTimeQEC
