-- Prove2me | Theorems.hex_1e.hex_58.Thm_AntiSymCheap_lemma_4
-- name    : AntiSymCheap.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:42.669779+00:00
-- url     : https://prove2.me/theorems/1e58e8f3-c3df-5d62-9061-8242aee48880
-- title:
--   Lemma 4: Algorithm 1 is implementable exactly in $\mathsf{QNC}^0_f$ (qudits encoded in $\lceil\log_2 d\rceil$ qubits)
-- statement:
--   There are a depth $D$ and an exponent $c$ such that for every local dimension $d\ge1$ and every $k$, with each qudit encoded in $m=\lceil\log_2 d\rceil$ qubits, there exist an admissible $W$ and two circuits $C_1,C_2$ over single-qubit unitaries, CNOT and unbounded fan-out. Both have depth $\le D$, and both their size and the number of work qubits are $\le(k(m+1)+2)^c$. Together they implement Algorithm 1 exactly on the encoded inputs:
--   - $C_1$ performs steps 1-3 and writes the outcome of the two-outcome measurement of step 4 into a flag qubit;
--   - $C_2$ performs the failure correction $U_A(W\otimes I)$ of step 6.
--   The ancilla of Algorithm 1 is in the unary encoding of the proof.
--
--   Differences from the source:
--   - generalization: the proof is written for d = 2^m ("To generalize to multiple qubits (i.e., d = 2^m)"), the lemma for Algorithm 1 at local dimension d → every d ≥ 1 and every k ≥ 0, each qudit in m = ⌈log₂ d⌉ qubits (binary label), exactness on the encoded inputs; reason: QNC⁰_f is a qubit circuit class, so a qudit is a register of qubits; for d = 2^m this is the proof's setting (m = ⌈log₂ 2^m⌉), and the controlled register swaps act the same way for every d; k = 0 is the trivial case (U_A = I)
--   - reading: QNC⁰_f: "polynomial-size, constant-depth circuits with unbounded fanout gates" → gate set = all single-qubit unitaries, CNOT, fan-out of every arity; depth ≤ D and size, work qubits ≤ (k(m + 1) + 2)^c with D, c independent of d, k; depth = number of ASAP layers; reason: standard QNC⁰_f basis ([HS05]); generalized Toffoli and parity are constant depth in it; the size bound is polynomial in the input size
--   - encoding: Algorithm 1 steps 1-6, measurement {|0⟩⟨0|, 1 − |0⟩⟨0|} → C1 = steps 1-3 plus computing [ancilla ≠ 0] into a flag qubit (measuring the flag is step 4); C2 = the correction U_A(W ⊗ I) of step 6 with the flag reset; ancilla in unary on k qubits as in the proof; reason: measuring the flag is exactly the two-outcome measurement of step 4; measuring the unary register itself would not be
--   - generalization: implementation on inputs with Π^k_anti ψ = ψ → C1 exact on every encoded ψ; C2 exact on every encoded input with no ancilla-|0⟩ component; reason: exactness on all inputs implies it on the algorithm's inputs
-- source:
--   arXiv:2610.06737v1, Lemma 4, p. 10

import Mathlib
import Definitions.hex_27.hex_e2.Def_AntiSymCheap_QNC0f

/-!
# Lemma 4

arXiv:2610.06737v1, Lemma 4, p. 10 (proof pp. 10-11).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 4 (p. 10): Algorithm 1 can be implemented in `QNC⁰_f`. Each qudit of dimension `d` is
encoded in `m = ⌈log₂ d⌉` qubits (for `d = 2^m`, the setting of the proof, every bit string is a
label). There are a depth bound `D` and a polynomial size bound `(k(m + 1) + 2)^c`, independent
of `d` and `k`, such that for every `d ≥ 1` and `k` some admissible `W` and two `QNC⁰_f`
circuits of depth `≤ D` and size (and number of work qubits) `≤ (k(m + 1) + 2)^c` implement
Algorithm 1 exactly on the encoded inputs: `C1` performs steps 1-3 and computes the outcome of
the measurement of step 4 into a flag qubit, and `C2` performs the failure correction
`U_A (W ⊗ I)` of step 6 (`IsQNC0fAlg1Impl`). -/
theorem lemma_4 :
    ∃ D c : ℕ, ∀ d k : ℕ, 1 ≤ d →
      ∃ (a : ℕ) (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (C1 C2 : Circuit qnc0fGates ((k + 1) * Nat.clog 2 d + k + 1 + a)),
        IsUniformPrep k W ∧ circuitDepth C1 ≤ D ∧ circuitDepth C2 ≤ D ∧
        C1.size ≤ (k * (Nat.clog 2 d + 1) + 2) ^ c ∧ C2.size ≤ (k * (Nat.clog 2 d + 1) + 2) ^ c ∧
        a ≤ (k * (Nat.clog 2 d + 1) + 2) ^ c ∧
        IsQNC0fAlg1Impl d (Nat.clog 2 d) k a W C1 C2 := by sorry

end AntiSymCheap
