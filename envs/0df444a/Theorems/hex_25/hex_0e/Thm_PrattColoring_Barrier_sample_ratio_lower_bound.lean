-- Prove2me | Theorems.hex_25.hex_0e.Thm_PrattColoring_Barrier_sample_ratio_lower_bound
-- name    : PrattColoring.Barrier.sample_ratio_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T20:26:35.396331+00:00
-- url     : https://prove2.me/theorems/250e82c0-70c6-4b99-9d46-db3b870eefd3
-- title:
--   Sampling ratio $\binom{q}{a} \ge (3k/(6k-1))^a \binom{m}{a}$ (proof of Thm 5.4)
-- statement:
--   This is the sampling estimate in the proof of Theorem 5.4 (the pair case of the final phase).
--
--   Let $k \ge 1$ and let $Q \subseteq V_R$ be finite sets with $|Q| = q$ and $|V_R| = m$, where
--   $$
--   q \ge \Big(\frac12 + \frac{1}{6k}\Big) m .
--   $$
--   Let $a$ be a natural number with $a \le m/(6k)$. Then a uniformly random $a$-subset $A$ of $V_R$ is contained in $Q$ with probability at least $2^{-\zeta a}$, where $2^{-\zeta} = \frac{1}{2 - 1/(3k)} = \frac{3k}{6k-1}$. In binomial form:
--   $$
--   \binom{q}{a} \;\ge\; \Big(\frac{3k}{6k-1}\Big)^{a} \binom{m}{a}.
--   $$
--
--   The proof in the source bounds each factor $\frac{q-\ell}{m-\ell}$ of $\binom{q}{a}/\binom{m}{a}=\prod_{\ell<a}\frac{q-\ell}{m-\ell}$ from below by $\frac{(1/2+1/(6k)) - 1/(6k)}{1-1/(6k)}$. This estimate is what lets the final phase guess the set $A$ assigned to a two-colour palette with only $2^{\zeta|A|}$ random repetitions.
--
--   **Formalization Note** The hypotheses are stated with natural numbers and without division: $(3k+1)m \le 6kq$ encodes $q \ge (1/2+1/(6k))m$, and $6ka \le m$ encodes $a \le m/(6k)$. The ratio is written multiplicatively to avoid dividing by $\binom{m}{a}$.
-- source:
--   R. Pratt, Breaking the 2^n barrier for graph k-coloring (STOC 2027 submission #690), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/690.pdf, p. 11, proof of Theorem 5.4, displayed chain bounding C(|Q|,|A|)/C(|V_R|,|A|) >= 2^{-zeta|A|}

import Mathlib

theorem PrattColoring.Barrier.sample_ratio_lower_bound (k q m a : ℕ) (hk : 1 ≤ k) (hqm : q ≤ m)
    (hq : (3 * k + 1) * m ≤ 6 * k * q) (ha : 6 * k * a ≤ m) :
    ((3 * k : ℝ) / (6 * k - 1)) ^ a * (m.choose a : ℝ) ≤ (q.choose a : ℝ) := by sorry
