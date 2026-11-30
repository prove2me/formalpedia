-- Prove2me | Theorems.hex_2e.hex_46.Thm_PrattColoring_Barrier_guess_size_lower_bound
-- name    : PrattColoring.Barrier.guess_size_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:57:12.161457+00:00
-- url     : https://prove2.me/theorems/2e469146-04ee-4c6e-80fd-356664696b7a
-- title:
--   $\lfloor m/(6k)\rfloor > m/(12k)$ (runtime of Thm 5.4)
-- statement:
--   This is the size estimate for the guessed set $A$ in the runtime analysis of Theorem 5.4.
--
--   Let $k\ge1$ and let $m=|V_R|$ be a natural number with $m\ge 6k$. Then the size $|A|=\lfloor m/(6k)\rfloor$ of the random set assigned to a palette satisfies
--
--   $$
--   \Big\lfloor \frac{m}{6k}\Big\rfloor \;>\; \frac{m}{12k}.
--   $$
--
--   Together with the lower bound $|V_R|\ge 2^{-2k-6}n$ this gives $|A|>n/(2^{2k+7}\cdot 6k)$, the linear lower bound on $|A|$ that makes the exponential rate of the final phase smaller than one.
--
--   **Formalization Note** The floor is natural-number division `m / (6 * k)`. The hypothesis $m\ge 6k$ is needed: for $m<6k$ the floor is $0$.
-- source:
--   R. Pratt, Breaking the 2^n barrier for graph k-coloring (STOC 2027 submission #690), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/690.pdf, p. 12, runtime analysis of Theorem 5.4: '|A| = floor(|V_R|/(6k)) > |V_R|/(12k)'

import Mathlib

theorem PrattColoring.Barrier.guess_size_lower_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 6 * k ≤ m) :
    (m : ℝ) / (12 * k) < ((m / (6 * k) : ℕ) : ℝ) := by sorry
