-- Prove2me | Theorems.hex_0e.hex_8f.Thm_QTimeLock_lemma_5_4
-- name    : QTimeLock.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:58.779836+00:00
-- url     : https://prove2.me/theorems/0e8ff652-6907-524c-8445-b11f364e1dcf
-- title:
--   Lemma 5.4 — QROM tagged one-wayness: $\Pr[G=1]\le 2^{-k}+2r\sqrt{(1+(p-1)\varepsilon)/2^k}$
-- statement:
--   Let $\{U_a\}_{a\in\{0,1\}^k}\subset U(2^n)$ be unitaries satisfying $|\langle x|U_a^\dagger U_{a'}|x'\rangle|\le\varepsilon$ for any distinct pairs $(a,x),(a',x')\in\{0,1\}^k\times\{0,1\}^n$, and let $p>0$ and $r\ge0$ be integers. Consider the following experiment $G$.
--
--   1. Let $H:\{0,1\}^k\times\{0,1\}^n\to\{0,1\}^\lambda$ be a random oracle.
--   2. The challenger samples independent uniform $a\in\{0,1\}^k$ and $x\in\{0,1\}^n$, and sets $z:=H(a,x)$.
--   3. It sends one copy of $U_a|x\rangle$ and $z$ to a computationally unbounded adversary.
--   4. The adversary makes $r$ rounds of $p$-parallel queries to $H$.
--   5. The adversary outputs $(a',x')$.
--   6. The experiment outputs $1$ iff $(a',x')=(a,x)$.
--
--   Then
--   $$\Pr[G=1]\ \le\ \frac1{2^k}+2r\sqrt{\frac{1+(p-1)\varepsilon}{2^k}} .\qquad(7)$$
--
--   The right-hand side is $\beta_{r,p,\varepsilon,N}$ with $N=2^k$; Corollary 5.5 amplifies it to the $\lambda$-fold experiment.
--
--   Differences from the source:
--   - reading: a computationally unbounded adversary making r rounds of p-parallel queries (Section 2.1) → QAdv: arbitrary isometric embedding of the input into q qubits, r query layers each followed by an arbitrary unitary, and a final arbitrary POVM; at most p oracle calls per layer, each call to one named oracle; reason: arbitrary workspace, mid-circuit measurements and channels are covered by purification and deferred measurement; unused query slots are absent calls; a call never superposes oracles, as Section 2.1 requires
--   - encoding: H : {0,1}^k × {0,1}^n → {0,1}^λ → H on bit strings indexed by Fin k ⊕ Fin n (the concatenation a‖x); reason: a pair (a, x) is the bit string a‖x; same function space
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 19, Lemma 5.4, Equation (7)

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments

set_option autoImplicit false

namespace QTimeLock

/-- **Lemma 5.4** (arXiv:2609.38894v1, p. 19). Let `{U_a}_{a∈{0,1}^k} ⊂ U(2^n)` satisfy
`|⟨x|U_a^† U_{a'}|x'⟩| ≤ ε` for any distinct pairs, and let `p > 0`, `r ≥ 0` be integers. In
experiment `G` — random oracle `H : {0,1}^k × {0,1}^n → {0,1}^λ`, uniform `(a, x)`, `z := H(a, x)`;
a computationally unbounded adversary receives one copy of `U_a|x⟩` and `z`, makes `r` rounds of
`p`-parallel queries to `H` and outputs `(a', x')`; `G = 1` iff `(a', x') = (a, x)` —
`Pr[G = 1] ≤ 1/2^k + 2r√((1 + (p − 1)ε)/2^k)` (Equation (7)). -/
theorem lemma_5_4 {k n lam : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε : OverlapLE U ε) (p r : ℕ) (hp : 0 < p)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (hA : A.WidthLE p) :
    gameG U A ≤
      1 / (2 : ℝ) ^ k + 2 * r * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k) := by sorry

end QTimeLock
