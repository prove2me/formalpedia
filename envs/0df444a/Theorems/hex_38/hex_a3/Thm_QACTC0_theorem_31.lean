-- Prove2me | Theorems.hex_38.hex_a3.Thm_QACTC0_theorem_31
-- name    : QACTC0.theorem_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:04.00877+00:00
-- url     : https://prove2.me/theorems/38a3305d-4e91-5c2c-bdbd-f6a3ab96f630
-- title:
--   Theorem 31 — a random constant-depth QAC circuit computes $\mathrm{Parity}^{\uparrow m}$, $m=n^{1.5}/\mathrm{polylog}(n)$
-- statement:
--   **Theorem 31.** For all exponents $c,c'$ there are $D$, $K$, $N$ such that for every $n\ge N$, with $m=\lfloor n^{3/2}/(\log_2 n)^{c'}\rfloor$, there is a finite probability distribution $\mu$ over depth-$D$ QAC circuits $C_r$ on at most $K(n+1)^K$ qubits with inputs $(\{0,1\}^n)^m$ such that for all $y_1,\dots,y_m\in\{0,1\}^n$
--   $$\Pr_{r\sim\mu}\big[C_r(y_1,\dots,y_m)=\mathrm{Parity}^{\uparrow m}(y_1,\dots,y_m)\big]\ge1-2^{-(\log_2 n)^c},$$
--   the probability being over $r$ and the measurement; $\mathrm{Parity}^{\uparrow m}(y_1,\dots,y_m)=\mathrm{Parity}(y_1)\cdot1_{y_1=\cdots=y_m}$.
--
--   Differences from the source:
--   - reading: $\mathrm{polylog}(n)$ and $2^{-\mathrm{polylog}(n)}$ → every prescribed $(\log_2 n)^c$ and $2^{-(\log_2 n)^c}$ (one statement per exponent), for all $n\ge N$; reason: the paper does not fix the exponents; the proof leaves them free and the corollaries need the strong reading; for small $n$ the bound $(\log n)^c/n$ exceeds $1$
--   - reading: $m=n^{1.5}/\mathrm{polylog}(n)$ → $m=\lfloor n^{3/2}/(\log_2 n)^{c'}\rfloor$ for every prescribed $c'$; reason: same reading of polylog; rounded down
--   - reading: an ensemble $\{C_r\}_r$ with $\Pr_r$ → a finite probability distribution $\mu$ on an index type `R`; reason: the proof draws $r$ uniformly from the even-weight strings
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 31, p. 26

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 31** (arXiv:2601.03243v1, p. 26). Let `m = n^{1.5}/polylog(n)`. There is an ensemble
`{C_r}_r` of constant-depth polynomial-size QAC circuits with
`Pr_r[C_r(y_1, …, y_m) = Parity^{↑m}(y_1, …, y_m)] ≥ 1 − 2^{−polylog(n)}` for all
`y_1, …, y_m ∈ {0,1}^n`. The ensemble is a finite probability distribution `μ` on an index type `R`;
the probability is over `r` and the measurement; `m = ⌊n^{3/2}/(log₂ n)^{c'}⌋`, error
`2^{−(log₂ n)^c}`, every `c, c'`, all `n ≥ N`. -/
theorem theorem_31 (c c' : ℕ) :
    ∃ D K N : ℕ, ∀ n m : ℕ, N ≤ n → m = ⌊(n : ℝ) ^ ((3 : ℝ) / 2) / Real.logb 2 n ^ c'⌋₊ →
      ∃ (R : Type) (_ : Fintype R) (μ : R → ℝ) (q : R → ℕ) (C : (r : R) → QACCircuit (Fin (q r)) D)
        (inp : (r : R) → Fin m × Fin n ↪ Fin (q r)) (out : (r : R) → Fin (q r)),
        (∀ r, 0 ≤ μ r) ∧ ∑ r, μ r = 1 ∧ (∀ r, q r ≤ K * (n + 1) ^ K) ∧
        ∀ Y : Fin m → Fin n → Bool,
          1 - (2 : ℝ) ^ (-(Real.logb 2 n ^ c)) ≤
            ∑ r, μ r * outputProb (C r) (inp r) (out r) (blocks Y) (parityLift n m Y) := by sorry

end QACTC0
