-- Prove2me | Theorems.hex_1b.hex_a0.Thm_QCEquivAnd_theorem_1_2
-- name    : QCEquivAnd.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:16.984122+00:00
-- url     : https://prove2.me/theorems/1ba07a08-b8cb-52c1-8bee-e7612ba19a3a
-- title:
--   Theorem 1.2 — $D^{cc}=O(Q^{cc\,7}(\log n)^2)$ and $D^{cc}=O(R^{cc\,5}(\log n)^2)$ for And-functions
-- statement:
--   There is an absolute constant $C$ such that for every $n\ge2$ and every Boolean function $f:\{0,1\}^n\to\{0,1\}$:
--   1. $$D^{cc}(f\circ\mathrm{And}_2)\ \le\ C\cdot Q^{cc}(f\circ\mathrm{And}_2)^7\cdot(\log_2 n)^2;$$
--   2. $$D^{cc}(f\circ\mathrm{And}_2)\ \le\ C\cdot R^{cc}(f\circ\mathrm{And}_2)^5\cdot(\log_2 n)^2.$$
--   Here $Q^{cc}$ is bounded-error quantum communication complexity with unlimited prior shared entanglement and $R^{cc}$ public-coin randomized communication complexity, both with error at most $1/3$.
--
--   Up to poly-logarithmic factors in $n$, deterministic, randomized and quantum communication complexity of every And-function are polynomially related.
--
--   Differences from the source:
--   - encoding: O(·) / Ω(·) → an explicit constant quantified before n and f (and every other datum); reason: the paper's asymptotic notation is with absolute constants (pp. 3–5, 10, 15–17)
--   - encoding: log → Real.logb 2; reason: any fixed base changes only the absolute constants
--   - reading: for every n (asymptotic bound with a (log n)-factor) → for every n ≥ 2; reason: at n = 1, log n = 0 makes the right side 0, while f = x₁ gives Dcc(f∘And2) ≥ 1; the asymptotic notation concerns n ≥ 2
--   - encoding: Qcc: bounded-error quantum communication with unlimited shared entanglement, in the model of [dW02] → PermInvCC.Qstar of the total function: qubit messages alternating between Alice and Bob (messages may be empty), an arbitrary input-independent initial unit vector on finitely many qubits, local unitaries, Bob measures one qubit; error ≤ 1/3 on every input; cost = qubits moved; reason: the standard entanglement-assisted model; empty messages make the fixed alternation general and the deferred-measurement principle covers intermediate measurements
--   - encoding: Rcc: public-coin randomized protocols with error ≤ 1/3 → PermInvCC.Rpub: a finite law on public coins and a protocol tree per coin value, leaf label as output; reason: on finite input sets finitely many coin values suffice; the output convention changes the cost by at most one bit, absorbed in the constants
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 3, Theorem 1.2 (proof on p. 17)

import Mathlib
import Definitions.hex_58.hex_31.Def_QCEquivAnd_Comm

namespace QCEquivAnd

/-- Theorem 1.2 (arXiv:2606.03249v1, p. 3): for every Boolean `f : {0,1}^n → {0,1}`,
1. `Dcc(f ∘ And2) = O(Qcc(f ∘ And2)^7 · (log n)^2)`;
2. `Dcc(f ∘ And2) = O(Rcc(f ∘ And2)^5 · (log n)^2)`;
with one absolute constant, for every `n ≥ 2`. -/
theorem theorem_1_2 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ f : Cube (Fin n) → Bool,
      (Dcc (andFun f) : ℝ) ≤ C * (Qcc (andFun f) : ℝ) ^ 7 * Real.logb 2 (n : ℝ) ^ 2 ∧
      (Dcc (andFun f) : ℝ) ≤ C * (Rcc (andFun f) : ℝ) ^ 5 * Real.logb 2 (n : ℝ) ^ 2 := by sorry

end QCEquivAnd
