-- Prove2me | Theorems.hex_14.hex_48.Thm_RobustQAC0_lemma_11
-- name    : RobustQAC0.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:50.221817+00:00
-- url     : https://prove2.me/theorems/1448f850-7ff5-5b9e-b553-9194811fa861
-- title:
--   Lemma 11 — exact $k$-versus-$n/2$ Hamming-weight test in QAC0 from $m_k=O(n^2)$ classical copies
-- statement:
--   There are constants $D,c$ such that for every even $n\ge2$ and every $k\in\{0,\dots,n\}\setminus\{n/2\}$ there is a QAC circuit $Q_k$ on $m_k n+a+1$ qubits ($m_k\le cn^2$ classical copies of $x\in\{0,1\}^n$, $a$ zero-initialized ancillas, one output qubit) of depth at most $D$ and size at most $c(n+1)^c$, such that for every $x\in\{0,1\}^n$, measuring the output qubit of $Q_k|x\rangle^{\otimes m_k}|0^a\rangle|0\rangle$:
--   - gives $1$ (accept) with probability $1$ if $|x|=n/2$;
--   - gives $1$ with probability $0$ (reject with certainty) if $|x|=k$.
--
--   Differences from the source:
--   - reading: "a QAC0 circuit $Q_k$" for every even $n$ and every $k$ → one depth bound $D$ and one size polynomial $c(n+1)^c$ for all even $n\ge2$ and all $k\ne n/2$; reason: QAC0 is a statement about a family; a fixed $n$ would be trivial
--   - encoding: $m_k=O(n^2)$ copies and polynomially many ancillas → $m_k\le cn^2$; the ancillas are bounded by the size $\le c(n+1)^c$; reason: explicit uniform constants; the size counts every qubit
--   - encoding: $|x\rangle^{\otimes m_k}$ → `copies mk x`: the $m_k$ copies block after block on wires $0,\dots,m_kn-1$, ancillas next, output last; reason: register layout only
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Lemma 11, p. 17

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns

namespace RobustQAC0

open QAlgorithms

/-- **Lemma 11**, arXiv:2610.02154v1, p. 17. There are constants `D, c` such that for every even
`n ≥ 2` and every `k ∈ {0, …, n} ∖ {n/2}` there is a QAC circuit `Q_k` (arbitrary single-qubit
unitaries and generalized Toffoli gates) on `m_k·n + a + 1` qubits — `m_k ≤ c n²` classical
copies of `x ∈ {0,1}^n`, `a` zero-initialized ancillas, one output qubit — of depth `≤ D` and
size `≤ c (n + 1)^c` (so `a ≤ c (n + 1)^c`), such that for every `x`, the output qubit of
`Q_k|x⟩^{⊗m_k}|0^a⟩|0⟩` measures to `1` (accept) with probability `1` if `|x| = n/2` and with
probability `0` (reject with certainty) if `|x| = k`. -/
theorem lemma_11 :
    ∃ D c : ℕ, ∀ n : ℕ, Even n → 2 ≤ n → ∀ k : ℕ, k ≤ n → k ≠ n / 2 →
      ∃ (mk a : ℕ) (Q : LCircuit qacGates (mk * n + a + 1)),
        mk ≤ c * n ^ 2 ∧ Q.depth ≤ D ∧ Q.size ≤ c * (n + 1) ^ c ∧
        ∀ x : Qubits n,
          (hammingWeight x = n / 2 → outProb a 1 Q.unitary (copies mk x) (fun _ => true) = 1) ∧
          (hammingWeight x = k → outProb a 1 Q.unitary (copies mk x) (fun _ => true) = 0) := by sorry

end RobustQAC0
