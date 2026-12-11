-- Prove2me | Theorems.hex_14.hex_5e.Thm_SharedBregman20261210_four_path_certified_gaps
-- name    : SharedBregman20261210.four_path_certified_gaps
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:43:00.258928+00:00
-- url     : https://prove2.me/theorems/145eda6c-1828-5010-b90e-9761a589d7ae
-- title:
--   Certified rate gaps at four rational two-scale mixture weights
-- statement:
--   For the fixed loss scales $1/20$ and $999/1000$ and entropy penalty weight $1/2$, the four rational witnesses below separate the optimized curvature rates. At each witness the named path has the stated upper bound, and every other path has the stated lower bound. The interval certificate and its use for open weight intervals are given below.
--
--   ## Proof by certified interval bounds
--
--   Set $s=1-u$, $S_w(s)=s A_w(1-s)$ and $K_c(s)=s k_c(1-s)$, where $k_c$ is the curvature on the chosen path. The signed error is $(pK_c-S_w)/(pK_c+1/2)$. For a trial rate $r<1$, one amplitude works on the whole state interval exactly when
--
--   $$
--     S_w(s)-r/2\;\le\;(1+r)pK_c(s),\qquad
--     (1-r)pK_c(s)\;\le\;S_w(s)+r/2 .
--   $$
--
--   Here are the rational witnesses and the certified bounds. An upper bound uses the displayed design in the winning path. The lower bound applies to the optimized rate on each of the other three paths. The table entries are exact decimals.
--
--   | Winning path | Weight $w$ | Shape $c$ | Amplitude $p$ | Winning rate at most | Other rates at least |
--   |---|---:|---:|---:|---:|---:|
--   | Arithmetic | 0.00332 | 0.02913 | 0.05493 | 0.00335 | 0.00355 |
--   | Power | 0.0303 | 0.7814 | 0.07226 | 0.01190 | 0.01270 |
--   | Geometric | 0.072 | 0.80045 | 0.12955 | 0.02850 | 0.02890 |
--   | Harmonic | 0.99 | 0.998999 | 0.98928 | 0.001 | 0.20 |
--
--   For each upper bound, bisect $[0,1]$ in $s$ and verify both inequalities in every cell using outward enclosures. The scaled loss is increasing. The scaled arithmetic, geometric and harmonic curvatures are respectively $(1-c)s+c$, $s^{1-c}$ and $s/(1-c+cs)$, so their endpoint values enclose them. For the power path, with $q=1+\sqrt{1-s}$, use $K_c=(s q^{-c}+s^{1-c}q^c)/2$ and enclose each factor monotonically. The four successful partitions have 206, 126, 135 and 1732 cells, respectively.
--
--   For each excluded path, test the two band inequalities at the rational states $s=i/192$ for $1\le i\le192$ and $s=i/2^k$ for $1\le i\le6$, $4\le k\le39$. At a given state they imply an interval for $p$. The function $k_c(u)$ is nondecreasing in $c$ on every path. On a shape cell $[c_-,c_+]$, compute lower bounds on $p$ at $c_+$ when the numerator $S_w-r/2$ is positive, and upper bounds on $p$ at $c_-$. Bisection on $[0,1]$ certifies that the largest lower bound exceeds the smallest upper bound in every cell. Ball arithmetic at 144-bit precision gives separating partitions of 2 to 10 cells per comparison. This excludes every real $p>0$ and every real $0\le c\le1$ at the trial rate.
--
--   Finally, each optimal path rate is $2$-Lipschitz in $w$. For a fixed design this follows from $0\le s(K_b-K_a)(1-s)\le1$ for the loss kernels $K_a,K_b$ and the denominator bound $pK_c(s)+1/2\ge1/2$. Taking the supremum over states and the infimum over designs preserves the constant. A weight interval of radius one eighth of the gap between the tabulated lower and upper bounds therefore preserves each strict comparison. The accompanying checks use interval arithmetic. A Lean verification of the interval computations remains open.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 2, Across families. Outward interval checks with exact rational witnesses and 144-bit ball arithmetic.

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.four_path_certified_gaps (path : Path) :
    let (w, upper, lower) : ℝ × ℝ × ℝ := match path with
      | .arithmetic => (83/25000, 67/20000, 71/20000)
      | .power => (303/10000, 119/10000, 127/10000)
      | .geometric => (9/125, 57/2000, 289/10000)
      | .harmonic => (99/100, 1/1000, 1/5)
    optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) path ≤ upper ∧
      ∀ other : Path, other ≠ path →
        lower ≤ optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) other := by sorry
