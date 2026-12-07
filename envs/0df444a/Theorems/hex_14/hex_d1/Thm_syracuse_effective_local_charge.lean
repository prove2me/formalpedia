-- Prove2me | Theorems.hex_14.hex_d1.Thm_syracuse_effective_local_charge
-- name    : syracuse_effective_local_charge
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:46:29.835126+00:00
-- url     : https://prove2.me/theorems/14d170bd-8b74-5f61-8f93-2d471e2a3195
-- title:
--   Effective local Brox charge for $3x+k$ arcs
-- statement:
--   Let $k>0$ be odd and let $x_0>0$. Write $c(u)$ for the Syracuse affine constant of a word $u$ ($c([\,])=0$, $c(a{:}u)=3^{|u|}+2^{a}c(u)$). A word $w=(a_1,\dots,a_N)$ of positive integers is *realized* from $x_0$ under the generalized Syracuse map $T_k(x)=(3x+k)/2^{v_2(3x+k)}$ when, for every prefix $u$ of $w$ of length $i\ge1$,
--   $$2^{\sum u}\,y_i=3^{i}x_0+k\,c(u)$$
--   for some odd natural number $y_i$; equivalently $x_0,y_1,\dots,y_N$ is a $T_k$-orbit and $a_i=v_2(3y_{i-1}+k)$ exactly. Suppose the last letter of $w$ is at least $2$, so $w$ consists of exactly $r\ge1$ complete runs, where $r$ is the number of letters $\ge2$, and let $y=y_N$ be the end state, $2^{H}y=3^{N}x_0+k\,c(w)$ with $N=|w|$, $H=\sum w$. If $y\le kB$, then with $\delta=\log_2 3$
--   $$\frac{\delta-1}{\delta^{r}-1}\,N\;<\;\log_2\bigl(k(B+1)\bigr)+\max\bigl(0,\;H-\delta N\bigr).$$
--
--   So an orbit segment with $r$ runs that ends at a state of normalized height at most $B$ has at most $(\delta^r-1)/(\delta-1)\cdot(\log_2(k(B+1))+\text{drift})$ odd steps. The constant $(\delta-1)/(\delta^r-1)$ is the loss in Brox's cyclic minimax lemma (T. Brox, Collatz cycles with few descents, Acta Arith. 92 (2000), Lemma 5.1); the inequality is the local, effective form of Brox's finiteness argument and gives effective area bounds for $3x+k$ cycles whose low-to-low arcs have boundedly many runs.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_effective_local_charge (k x₀ y r : ℕ) (B : ℝ) (w : List ℕ)
    (hk : Odd k) (hx : Odd x₀)
    (hreal : ∀ i < w.length, ∃ z : ℕ, Odd z ∧
      2 ^ (w.take (i + 1)).sum * z =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (hy : 2 ^ w.sum * y = 3 ^ w.length * x₀ + k * syracuseAffineConstant w)
    (hlast : ∃ b, w.getLast? = some b ∧ 2 ≤ b)
    (hr : (w.filter (fun a => 2 ≤ a)).length = r)
    (hyB : (y : ℝ) ≤ (k : ℝ) * B) :
    (Real.logb 2 3 - 1) / (Real.logb 2 3 ^ r - 1) * (w.length : ℝ) <
      Real.logb 2 ((k : ℝ) * (B + 1)) +
        max 0 ((w.sum : ℝ) - Real.logb 2 3 * (w.length : ℝ)) := by
  sorry
