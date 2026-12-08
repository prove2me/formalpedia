-- Prove2me | Theorems.hex_2c.hex_b1.Thm_RobustQAC0_theorem_9
-- name    : RobustQAC0.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:56.147065+00:00
-- url     : https://prove2.me/theorems/2cb1c2bf-4718-5d27-96aa-43e796863f5b
-- title:
--   Theorem 9 — $H$, $S$, generalized Toffoli are universal for QAC0, depth $\le Kd$ (corrected: $(1+\log_2 s)^2$ for $\log^2 s$, $\max(1,1/\varepsilon)$ for $1/\varepsilon$)
-- statement:
--   Hadamard, $S$ and generalized Toffoli are universal for QAC0, with the quantitative meaning of Theorem 1 (p. 3, "See also Theorem 9"): there is a constant $K\ge1$ such that for every QAC circuit $Q$ (arbitrary single-qubit unitaries and generalized Toffoli gates) on $n$ qubits, of depth $d$ and size $s$ (gates plus qubits), and every $\varepsilon>0$, there is a circuit $\tilde Q$ on $m+n$ qubits ($m$ ancillas) consisting only of $H$, $S$ and generalized Toffoli gates $U_{\mathrm{AND}_k}$ ($k\ge1$) with
--   - depth at most $Kd$;
--   - size at most $K\,s\,(1+\log_2s)^2\max(1,1/\varepsilon)$;
--   - $m+n\le K\big(n+s\,(1+\log_2s)^2\max(1,1/\varepsilon)\big)$;
--   - $\big\|\tilde Q|0^m\rangle|\psi\rangle-|0^m\rangle Q|\psi\rangle\big\|\le\varepsilon$ for every $n$-qubit state $|\psi\rangle$ (Definition 5).
--
--   The constant $K$ is chosen before $Q$ and $\varepsilon$.
--
--   Differences from the source:
--   - reading: "universal for QAC0" (Theorem 9), quantified in Theorem 1: depth $O(d)$, size $O(s\log^2s/\epsilon)$, $O(n+s\log^2s/\epsilon)$ qubits → one constant $K\ge1$ before $Q,\varepsilon$; depth $\le Kd$, size and qubit bounds as stated; reason: Theorem 1 is the paper's own quantitative statement of Theorem 9; its "found efficiently" clause is not formalized (uniformity and running time are not quantified, p. 6)
--   - reading: "operator-norm distance at most $\epsilon$ from $I_m\otimes Q$" (Theorem 1) → Definition 5: $\|\tilde Q|0^m\rangle|\psi\rangle-|0^m\rangle Q|\psi\rangle\|\le\varepsilon$ for every state $\psi$, no phase freedom; reason: p. 8 ("Section 3 uses amplitude amplification to convert an approximate block encoding ... into an approximation satisfying Definition 5") and p. 15 ("the resulting circuit is an $\epsilon$-approximation"); the LCU circuit of Lemma 8 is correct only on the all-zero ancilla block, so the literal operator-norm reading on all ancilla inputs is not what the proof gives
--   - correction: size $O(s\log^2 s/\epsilon)$, qubits $O(n+s\log^2s/\epsilon)$ → $(1+\log_2 s)^2$ in place of $\log^2 s$; reason: boundary: at $s=1$ (one qubit, no gate) the printed bound is $0$ while every circuit has size $\ge1$; for $s\ge2$ the two agree up to a factor $4$
--   - correction: $1/\epsilon$ in the size and qubit bounds → $\max(1,1/\varepsilon)$; reason: boundary: every circuit on $\ge n$ qubits has size $\ge n$, so for large $\varepsilon$ the printed $K s\log^2s/\epsilon$ falls below $n$ and the printed statement is false; for $\varepsilon\le1$ the two agree. The proof gives $O(k\log^2(k/\epsilon))$ ancillas (p. 15) and calls Lemma 8 with $\epsilon/(3k+1)<1/2$, which implies the corrected bound
--   - encoding: size = "total number of gates in $C$ and qubits that $C$ operates on" (p. 7) → `LCircuit.size` = number of gates + number of wires of the register; reason: the register is the set of qubits the circuit operates on
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Theorem 9, p. 14

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_93.hex_43.Def_RobustQAC0_Approx

namespace RobustQAC0

open QAlgorithms

/-- **Theorem 9** (Hadamard, `S` and generalized Toffoli are universal for QAC0),
arXiv:2610.02154v1, p. 14, with the quantitative meaning of Theorem 1, p. 3
(corrected at the boundary: `(1 + log₂ s)²` for `log² s`, `max(1, 1/ε)` for `1/ε`).

There is a constant `K ≥ 1` such that for every QAC circuit `Q` (arbitrary single-qubit
unitaries and generalized Toffoli gates) on `n` qubits, of depth `d` and size `s`
(gates plus qubits), and every `ε > 0`, there is a circuit `Q̃` on `m + n` qubits
(`m` ancillas first) consisting only of `H`, `S` and generalized Toffoli gates, with
* depth `≤ K d`,
* size `≤ K s (1 + log₂ s)² max(1, 1/ε)`,
* `m + n ≤ K (n + s (1 + log₂ s)² max(1, 1/ε))` qubits,
* `‖Q̃|0^m⟩|ψ⟩ − |0^m⟩Q|ψ⟩‖ ≤ ε` for every `n`-qubit state `ψ` (Definition 5: ancillas returned
  to `|0^m⟩`, no global-phase freedom). -/
theorem theorem_9 :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (Q : LCircuit qacGates n) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (Qt : LCircuit hsToffoliGates (m + n)),
        (Qt.depth : ℝ) ≤ K * Q.depth ∧
        (Qt.size : ℝ) ≤
          K * ((Q.size : ℝ) * (1 + Real.logb 2 Q.size) ^ 2 * max 1 (1 / ε)) ∧
        ((m + n : ℕ) : ℝ) ≤
          K * ((n : ℝ) + (Q.size : ℝ) * (1 + Real.logb 2 Q.size) ^ 2 * max 1 (1 / ε)) ∧
        ApproximatesWithAncillas m Qt.unitary Q.unitary ε := by sorry

end RobustQAC0
