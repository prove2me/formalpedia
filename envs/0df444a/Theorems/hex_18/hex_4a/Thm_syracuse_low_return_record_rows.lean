-- Prove2me | Theorems.hex_18.hex_4a.Thm_syracuse_low_return_record_rows
-- name    : syracuse_low_return_record_rows
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T20:18:18.9454+00:00
-- url     : https://prove2.me/theorems/184a6e98-70a2-5569-9110-d2115dc8ad93
-- title:
--   Record-weighted length bound for low returns of the Syracuse map
-- statement:
--   Let $X_0,X_1,\dots,X_r$ be natural numbers such that each $X_{i+1}$ arises from $X_i$ by one run of the Syracuse map $x\mapsto(3x+1)/2^{v}$: for run data $m_i,b_i\ge0$ and the valuation word $u_i=(1^{m_i},\,b_i+1)$,
--   $$2^{\sum u_i}X_{i+1}=3^{|u_i|}X_i+c(u_i),$$
--   where $c$ is the Syracuse affine constant. Suppose $X_0\le B$, and let $S$ be the number of *fresh records* among $X_1,\dots,X_{r-1}$, i.e. indices $1\le q<r$ with $X_q>X_j$ for all $j<q$ (including $j=0$). Then the number $N=\sum_{i<r}(m_i+1)$ of odd steps satisfies, with $\delta=\log_2 3$,
--   $$N\le\log_2(B+1)\cdot r\cdot\delta^{S}.$$
--
--   Each run of $a$ odd steps starts at a state with $2^a\le X+1$, and a run raises $\log_2(X+1)$ by at most a factor $\delta$; only fresh records can raise the running cap. Summed over the returns between consecutive low points of an ordinary cycle, this gives the record-depth dichotomy: a hypothetical cycle with few runs must contain a low return with many nested fresh maxima.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_low_return_record_rows (X m b : ℕ → ℕ) (r B : ℕ)
    (hstart : X 0 ≤ B)
    (hrun : ∀ i < r,
      2 ^ (List.replicate (m i) 1 ++ [b i + 1]).sum * X (i + 1) =
        3 ^ (List.replicate (m i) 1 ++ [b i + 1]).length * X i +
          syracuseAffineConstant (List.replicate (m i) 1 ++ [b i + 1])) :
    ((∑ i ∈ Finset.range r, (m i + 1) : ℕ) : ℝ) ≤
      Real.logb 2 ((B : ℝ) + 1) * (r : ℝ) *
        (Real.logb 2 3) ^ ((Finset.Ico 1 r).filter (fun q => ∀ k < q, X k < X q)).card := by
  sorry
