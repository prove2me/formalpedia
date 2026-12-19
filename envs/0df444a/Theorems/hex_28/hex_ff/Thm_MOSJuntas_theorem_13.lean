-- Prove2me | Theorems.hex_28.hex_ff.Thm_MOSJuntas_theorem_13
-- name    : MOSJuntas.theorem_13
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:29:33.093426+00:00
-- url     : https://prove2.me/theorems/28ffa0ad-6721-58d4-8e32-18e799e35650
-- title:
--   Theorem 13 (Mossel–O'Donnell–Servedio) — no nonconstant Boolean function is strongly biased beyond size 2n/3
-- statement:
--   Let $g:\{0,1\}^n\to\{0,1\}$ be a nonconstant Boolean function that is *strongly biased up to size $t$*: $\hat g(\emptyset)\neq0$, and $\hat g(S)=0$ for every $S$ with $1\le|S|<t$. Then
--
--   $$t\;\le\;\tfrac23\,n.$$
--
--   This is the Fourier half of the structural dichotomy behind the Mossel–O'Donnell–Servedio junta-learning algorithm. Take an unbalanced $k$-junta and any $t>\tfrac23k$. It must have a nonzero Fourier coefficient of some degree $1\le|S|<t$, so one of its relevant variables can be found by estimating the coefficients of degree below $t$. Theorem 12 handles the balanced case.
--
--   **Conventions.** Boolean values are encoded as $\mathrm{true}\mapsto -1$, $\mathrm{false}\mapsto +1$, as in the source's $\langle\mathbb R,+1,-1\rangle$-representation. The Fourier coefficient $\hat g(S)$ is $2^{-n}\sum_x \chi_S(x)\,g(x)$ with $\chi_S(x)=\prod_{i\in S}(-1)^{x_i}$. The formal statement uses the unnormalised sum, which vanishes exactly when $\hat g(S)$ does. The hypothesis that $g$ is nonconstant is necessary and is used in the source's proof ($0<|\hat g(\emptyset)|<1$, and Regev's proof says "since $g$ is nonconstant"). A constant function is strongly biased up to every size, so the printed statement, which omits the word, is false without it. The bound is stated as $3t\le 2n$ in $\mathbb N$.
-- source:
--   E. Mossel, R. O'Donnell and R. A. Servedio, "Learning juntas", Proceedings of the 35th Annual ACM Symposium on Theory of Computing (STOC 2003), pp. 206-212 (author preprint https://www.cs.cmu.edu/~odonnell/papers/juntas.pdf; journal version "Learning functions of k relevant variables", J. Comput. Syst. Sci. 69(3):421-434, 2004), Section 4, Definition 11 (strongly balanced / strongly biased up to size t: \hat g(S)=0 for all 1<=|S|<t, with \hat g(\emptyset)=0, resp. !=0; the definitions are credited there to Bernasconi) and Theorem 13 (p. 8 of the preprint): "If g is a Boolean function on n bits which is strongly biased up to size t, then t <= 2n/3." Both of the source's proofs (the degree-3 polynomial argument and O. Regev's squaring argument, reproduced there) use that g is nonconstant (0 < |c_emptyset| < 1). The statement is false for constant g, which is strongly biased up to every size, so the hypothesis 'g nonconstant' is added explicitly. t <= 2n/3 is written 3t <= 2n.

import Mathlib

theorem MOSJuntas.theorem_13 {n t : ℕ} (g : (Fin n → Bool) → Bool) (hnc : ∃ x y, g x ≠ g y)
    (hbias : ∑ x : Fin n → Bool, (if g x then (-1 : ℤ) else 1) ≠ 0)
    (hS : ∀ S : Finset (Fin n), 0 < S.card → S.card < t →
      ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) = 0) :
    3 * t ≤ 2 * n := by sorry
