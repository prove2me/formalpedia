-- Prove2me | Theorems.hex_09.hex_53.Thm_QACTC0_corollary_30
-- name    : QACTC0.corollary_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:24.61589+00:00
-- url     : https://prove2.me/theorems/09532c26-d2d1-5a75-a9f9-cb722ea1d6d4
-- title:
--   Corollary 30 — $\mathrm{EX}_k$ with one copy ($1-2^{-\mathrm{polylog}}$, $\mathrm{polylog}/n$) and with $n/\mathrm{polylog}(n)$ copies
-- statement:
--   **Corollary 30.** (i) For every exponent $c$ there are $D$, $K$, $N$ such that for every $n\ge N$ and $0\le k\le n$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits outputs $1$ with probability at least $1-2^{-(\log_2 n)^c}$ if $\mathrm{EX}_k(x)=1$, and outputs $0$ with probability at least $(\log_2 n)^c/n$ if $\mathrm{EX}_k(x)=0$. (ii) As a consequence, for all exponents $c,c'$ there are $D$, $K$, $N$ such that for every $n\ge N$ and $0\le k\le n$, from $m=\lceil n/(\log_2 n)^{c'}\rceil$ identical copies of $x$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits decides $\mathrm{EX}_k$ with completeness $1-2^{-(\log_2 n)^c}$ and soundness $2^{-(\log_2 n)^c}$.
--
--   Differences from the source:
--   - reading: $\mathrm{polylog}(n)$ and $2^{-\mathrm{polylog}(n)}$ → every prescribed $(\log_2 n)^c$ and $2^{-(\log_2 n)^c}$ (one statement per exponent), for all $n\ge N$; reason: the paper does not fix the exponents; the proof leaves them free and the corollaries need the strong reading; for small $n$ the bound $(\log n)^c/n$ exceeds $1$
--   - reading: $m=n/\mathrm{polylog}(n)$ copies → $m=\lceil n/(\log_2 n)^{c'}\rceil$ for every prescribed $c'$; reason: same reading of polylog; rounded up to an integer
--   - encoding: given $m$ identical copies $|x,x,\dots,x\rangle$ → input $(j,i)\mapsto x_i$ on `Fin m × Fin n` (`copies m x`), correctness required on such inputs only; reason: the paper's promise (p. 16); the total version is the lift $f^{\uparrow m}$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 30, p. 26

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 30** (arXiv:2601.03243v1, p. 26). For every `n` and `0 ≤ k ≤ n`, a constant-depth
polynomial-size QAC circuit outputs `1` with probability at least `1 − 2^{−polylog(n)}` if
`EX_k(x) = 1` and `0` with probability at least `polylog(n)/n` if `EX_k(x) = 0`. As a consequence,
`m = n/polylog(n)` input copies suffice to decide `EX_k` with completeness `1 − 2^{−polylog(n)}` and
soundness `2^{−polylog(n)}`. Both clauses; polylogs are every prescribed exponent (`c` for the
errors, `c'` for the copy saving, `m = ⌈n/(log₂ n)^{c'}⌉`), for all `n ≥ N`. -/
theorem corollary_30 :
    (∀ c : ℕ, ∃ D K N : ℕ, ∀ n k : ℕ, N ≤ n → k ≤ n →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          (exFn n k x = true →
            1 - (2 : ℝ) ^ (-(Real.logb 2 n ^ c)) ≤ outputProb C inp out x true) ∧
          (exFn n k x = false → Real.logb 2 n ^ c / n ≤ outputProb C inp out x false)) ∧
    (∀ c c' : ℕ, ∃ D K N : ℕ, ∀ n k m : ℕ, N ≤ n → k ≤ n →
      m = ⌈(n : ℝ) / Real.logb 2 n ^ c'⌉₊ →
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin m × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          (exFn n k x = true →
            1 - (2 : ℝ) ^ (-(Real.logb 2 n ^ c)) ≤ outputProb C inp out (copies m x) true) ∧
          (exFn n k x = false →
            outputProb C inp out (copies m x) true ≤ (2 : ℝ) ^ (-(Real.logb 2 n ^ c)))) := by sorry

end QACTC0
