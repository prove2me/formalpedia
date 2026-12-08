-- Prove2me | Theorems.hex_33.hex_d5.Thm_ImprovedSteinerForest_Main_good_block_coefficients_nonneg
-- name    : ImprovedSteinerForest.Main.good_block_coefficients_nonneg
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:45.65663+00:00
-- url     : https://prove2.me/theorems/33d52425-b734-5f2f-b040-c41423ba481a
-- title:
--   Lemma 8.1, good-block part: all good-block coefficients are nonnegative
-- statement:
--   Use the 72 fixed positive rational weights of Appendix F of *Improved Steiner Forest Approximation via Cut Spaces*, with every tabulated numerator divided by $10^{14}$. The quantities $w_b,w_s,w_r,w_p$ are the budget, size, rounding and pair weights. Menu row $i$ has weight $\omega_i$, menu $(u_i,v_i)$, reference rule $D_i$, and charge $\kappa_i$. All algorithm parameters and rational bounds are those of Section 8.1: $g=1943/1000$, $\varepsilon=6005367/10^8$, $\eta=10^{-6}$, $b=2611195029/10^{10}$ and $\overline a=2798113338/10^{10}$.
--
--   For a good block, let $n\ge2$ be its number of reference moats and let $j\ge1$ be the integer state parameter, with $2j\le n$. Let $\zeta_i(n,j)$ be the good-block score for row $i$ from Appendix D, and let $\underline\omega(n)$ be the rational saving profile of Section 8.1. Define the expanded coefficient from equation (F.1):
--   $$
--   c^G_{n,j}=w_s-2\varepsilon w_b+
--   \left[-\overline a-\eta+b\left(2-\frac2n\right)+\frac{\underline\omega(n)}n\right]w_r
--   +\left[g\mathbf1_{n=2}+\frac g3\mathbf1_{n=3}-\frac2n\right]w_p
--   +\sum_i\frac{\omega_i}{u_i}\zeta_i(n,j).
--   $$
--   Then
--   $$c^G_{n,j}\ge0\qquad\text{for every pair of integers }n\ge2,\ 1\le j,\ 2j\le n.$$
--
--   This is the good-block part of the exact coefficient certificate in Lemma 8.1. It ensures that every integrated good-block count has a nonnegative coefficient in the weighted inequality.
--
--   **Formalization Note.** The coefficient is the existing function `cG` in `ImprovedSteinerForest.Main.Certificate`; its domain is natural-number block states.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (p. 40), Appendix F.1, equations (F.1)-(F.2) (p. 65), Appendix F.2 (pp. 66-67), with score bounds in Section 7 and Appendix D. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.good_block_coefficients_nonneg (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : 2 * j ≤ n) : 0 ≤ cG n j := by sorry
