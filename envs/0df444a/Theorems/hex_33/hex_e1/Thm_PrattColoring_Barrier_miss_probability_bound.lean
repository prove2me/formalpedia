-- Prove2me | Theorems.hex_33.hex_e1.Thm_PrattColoring_Barrier_miss_probability_bound
-- name    : PrattColoring.Barrier.miss_probability_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:04:26.418797+00:00
-- url     : https://prove2.me/theorems/33e1c465-8f37-5c9b-bb3b-737d43ded722
-- title:
--   $(1-\ln(4k)/T)^T \le 1/(4k)$ (proof of Thm 5.4)
-- statement:
--   This is the estimate in the proof of Theorem 5.4 that bounds the probability that a vertex misses one colour class when a random set of density $\sigma=\ln(4k)/T$ is sampled.
--
--   Let $k\ge 1$ and let $T$ be a natural number with $T\ge\ln(4k)$. Then
--
--   $$
--   \Big(1-\frac{\ln(4k)}{T}\Big)^{T}\;\le\;e^{-\ln(4k)}\;=\;\frac{1}{4k}.
--   $$
--
--   In the source, a vertex $v\in U_{R_0}$ has at least $T$ neighbours of each colour $i\in R_0$. Each is missed by the sample with probability at most $1-\sigma$, so $v$ misses all of them with probability at most $(1-\sigma)^T<1/(4k)$. A union bound over $R_0$ then shows that $v$ sees every colour of $R_0$ with probability greater than $3/4$.
--
--   **Formalization Note** The hypothesis $T\ge\ln(4k)$ makes the base $1-\ln(4k)/T$ nonnegative.
-- source:
--   R. Pratt, Breaking the 2^n barrier for graph k-coloring (STOC 2027 submission #690), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/690.pdf, p. 11, proof of Theorem 5.4: 'at most (1 - ln(4k)/T)^T < e^{-ln(4k)} = 1/(4k)'

import Mathlib

theorem PrattColoring.Barrier.miss_probability_bound (k T : ℕ) (hk : 1 ≤ k) (hT : Real.log (4 * k) ≤ T) :
    (1 - Real.log (4 * k) / T) ^ T ≤ 1 / (4 * k) := by sorry
