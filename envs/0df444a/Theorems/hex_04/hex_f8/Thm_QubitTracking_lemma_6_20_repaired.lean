-- Prove2me | Theorems.hex_04.hex_f8.Thm_QubitTracking_lemma_6_20_repaired
-- name    : QubitTracking.lemma_6_20_repaired
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:51:06.495082+00:00
-- url     : https://prove2.me/theorems/04f85c0d-4d76-5b8a-b66b-d681066a01b9
-- title:
--   Lemma 6.20 with m_1 >= 1 — at BeforeSplit the b_0 branches are nearly orthogonal
-- statement:
--   Let $n(\lambda)\ge\lambda$, $n_e(\lambda)$, $m_0(\lambda)$, $m_1(\lambda)$ be polynomially bounded with $m_1(\lambda)\ge 1$ for $\lambda\ge1$, and let $\mathcal A$ be an efficient adversary in the multi-stage search monogamy-of-entanglement game of Definition 6.1 whose non-abort probability is at least an inverse polynomial. Let $|\psi\rangle$ be the state of the key register, the anchor and $\mathbf{LMRB}$ at `BeforeSplit` conditioned on $\mathcal A^0_M$ not aborting, with $\mathsf{sk}$ purified in the key register and $b_0$ purified in $\mathbf B$, and let $\varepsilon(\lambda)$ be the losing probability conditioned on not aborting. Then there is a negligible $\nu$, which may depend on the adversary, such that
--   $$\mathrm{Tr}\big(|+\rangle\langle+|_{\mathbf B}\,|\psi\rangle\langle\psi|\big)\le 2^{-m_0}+2\sqrt2\,\varepsilon(\lambda)^{1/2}+\nu(\lambda),\qquad|+\rangle_{\mathbf B}=2^{-m_0/2}\sum_{b_0}|b_0\rangle.$$
--
--   The paper states on p. 48: "We have, $\mathrm{Tr}\big(|+\rangle\langle+|_{\mathbf B}\cdot|\psi\rangle\langle\psi|\big)\le\frac{1}{2^{m_0}}+2\sqrt2\,\varepsilon^{1/2}+\mathsf{negl}(\lambda)$".
--
--   **Formalization Note** The hypothesis $m_1(\lambda)\ge1$ is added: with $m_1=0$ the stage-1 answer is empty, so the second stage of the game asks for nothing. It is asked only for $\lambda\ge1$, since the negligible function can take any nonnegative value at $\lambda=0$. Otherwise the statement is that of `QubitTracking.lemma_6_20`, with the same binders: the left side is `MSAdv.plusOverlap`, the adversary model is `MSAdv`, and "inverse polynomial" is $1\le p(\lambda)\,\Pr[\ne\bot]$ for a polynomially bounded $p$.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 48, Lemma 6.20.

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

namespace QubitTracking

theorem lemma_6_20_repaired (n ne m0 m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm0 : PPADSIS.SubexpSIS.PolyBounded m0)
    (hm1 : PPADSIS.SubexpSIS.PolyBounded m1) (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) (m0 l) (m1 l)) (hA : MSEfficient A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l, (A l).plusOverlap ≤
        1 / (2 : ℝ) ^ (m0 l) + 2 * Real.sqrt 2 * Real.sqrt ((A l).lossGivenNotAbort .search) +
          ν l := by sorry

end QubitTracking
