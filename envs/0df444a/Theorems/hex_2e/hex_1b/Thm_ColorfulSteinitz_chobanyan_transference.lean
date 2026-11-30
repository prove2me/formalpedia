-- Prove2me | Theorems.hex_2e.hex_1b.Thm_ColorfulSteinitz_chobanyan_transference
-- name    : ColorfulSteinitz.chobanyan_transference
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:36.607142+00:00
-- url     : https://prove2.me/theorems/2e1baad6-54ba-594c-bade-eeae3f07e9fa
-- title:
--   Chobanyan's transference theorem: Steinitz constant $\le$ sign constant
-- statement:
--   Let $E$ be a real normed space, $L,V\in\mathbb R$, and let $a_1,\dots,a_n\in E$ satisfy $\|a_i\|\le L$ and $\sum_{i=1}^na_i=0$. Assume the sign property with constant $V$: for every finite sequence $w_1,\dots,w_N$ of vectors of norm at most $L$ there are signs $\varepsilon_i\in\{-1,1\}$ with $\|\sum_{i\le m}\varepsilon_iw_i\|\le V$ for all $m\le N$. Then there is a reordering $\sigma$ of $a_1,\dots,a_n$ with
--
--   $$\Big\|\sum_{i=1}^ma_{\sigma(i)}\Big\|\le V\qquad\text{for every }m\in\{0,\dots,n\}.$$
--
--   This is Chobanyan's transference theorem: the best Steinitz constant of a norm is at most its best sign-sequence constant, $U(K)\le V(K)$, in the case $k=1$ of Bárány's notation. Bárány's Theorem 2.2 ($U(K)\le2V(K)$ for $k\times n$ matrices) follows the same proof scheme. Combined with the Bárány–Grinberg sign theorem it gives a Steinitz lemma with constant $2d-1$ in any $d$-dimensional normed space.
--
--   **Formalization Note** The norm is that of an arbitrary real normed space, with a general entry bound $L$; prefix sums are indexed by $i<m$ in $\mathrm{Fin}\,n$.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, p. 3: 'Another ingredient of the proof is Chobanyan's transference theorem [3] ... It is about sequences of vectors a_1, ..., a_N ∈ K ⊂ R^d so it is case k = 1 of U(K) and V(K) and says that U(K) ≤ V(K).' Original: S. Chobanyan, Convergence a.s. of rearranged random series in Banach space and associated inequalities, Probability in Banach spaces 9, Progr. Probab. 35 (1994), 3–29.

import Mathlib

namespace ColorfulSteinitz

theorem chobanyan_transference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (a : Fin n → E) (L V : ℝ) (hL : ∀ i, ‖a i‖ ≤ L) (hsum : ∑ i, a i = 0)
    (hV : ∀ (N : ℕ) (w : Fin N → E), (∀ i, ‖w i‖ ≤ L) →
      ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤ V) :
    ∃ σ : Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖ ≤ V := by
  sorry

end ColorfulSteinitz
