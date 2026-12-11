-- Prove2me | Theorems.hex_1e.hex_b1.Thm_FixedEntropy20261210_randomized_quadratic_lower
-- name    : FixedEntropy20261210.randomized_quadratic_lower
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T10:34:13.343674+00:00
-- url     : https://prove2.me/theorems/1eb114cd-d7ec-5bf5-83a9-aa0ed2244cc9
-- title:
--   Randomized quadratic-dimensional lower bound with a fixed hard objective
-- statement:
--   Let $T\ge1$, $L>0$, and $d\ge128(4T+1)^2$. In the same fixed-negative-entropy oracle model, every randomized rule with at most $T$ queries on each run has some fixed valid objective for which the expected objective error is at least
--   $$
--   \frac{3L}{16(4T+1)}.
--   $$
--   The input is fixed before averaging over the algorithm's random seed. Combined with the deterministic upper bound, this yields a tight order $L/T$ when the dimension also has a fixed quadratic upper bound.
--
--   ## Proof by a pre-sampled coordinate order
--
--   Let $N=4T+1$ and $\delta=1/(4N^2)$, and draw distinct coordinates $j_1,\ldots,j_N$ uniformly in order, independently of the algorithm's seed. At prefix $i$ define $g_i(z)=\max_{s\le i}\{-z_{j_s}-(s-1)\delta\}$ and consider the right KL envelope $F_i(x)=L\min_{z\in\Delta_d}\{g_i(z)/2+D_{\rm KL}(x,z)\}$. Joint convexity proves convexity, and expansion of the KL term makes $h-F_i/L$ a supremum of affine functions. At an interior query its unique minimizer $z$ satisfies $x_j/z_j=\mu-\alpha_j/2$ with $\mu\ge1$ and active-atom weights $0\le\alpha_j\le1$, so $z_j\le2x_j$.
--
--   For each fixed seed, reveal the prefix until its newest coordinate has query mass at most $\delta/4$. The bound on $z$ then makes all future atoms strictly inactive at the current minimizer, with strictness preserved in a neighborhood of the query. Adding the future atoms raises the inner objective pointwise and leaves its value at this minimizer unchanged. Thus the prefix and full objective $F_N$ agree locally, preserving both reported value and tangent gradient.
--
--   At each reveal there are at most $4/\delta$ coordinates of larger mass, so the conditional failure probability is below $1/4$ at the stipulated dimension. Use at most $4T$ reveals. The expected failure count is at most $T$, and failure to answer all $T$ queries in that budget requires more than $3T$ failures. The success probability is at least $2/3$. Conditional on a completed history, $j_N$ is still uniform among the unexposed coordinates. The output mass there is at most $\delta/4$ with conditional probability at least $3/4$.
--
--   On the intersection of these events, the last atom gives $F_N(\widehat x)/L\ge -\widehat x_{j_N}-(N-1)\delta/2$, using $z_{j_N}\le2x_{j_N}$ and continuity at a boundary output. Evaluating at the uniform distribution on all $N$ selected coordinates yields $\min F_N\le -L/(2N)$. Thus the gap is at least $3L/(8N)$ with probability at least $1/2$ over objectives for each fixed seed. Average over the seed and use the same finite objective distribution to select a fixed instance with expected error at least $3L/(16N)$.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026). Randomized extension after Contribution 3. Author note Randomized serial complexity for fixed-negative-entropy relative smoothness, Section 5 (9 December 2026).

import Definitions.hex_e0.hex_c3.Def_FixedEntropy20261210_Randomized

open FixedEntropy20261210

theorem FixedEntropy20261210.randomized_quadratic_lower
    (d T : ℕ) (L : ℝ) (hT : 1 ≤ T) (hL : 0 < L) (hd : 128 * (4*T+1)^2 ≤ d) :
    RandomUnavoidable d T L (3 * L / (16 * (4*(T : ℝ)+1))) := by sorry
