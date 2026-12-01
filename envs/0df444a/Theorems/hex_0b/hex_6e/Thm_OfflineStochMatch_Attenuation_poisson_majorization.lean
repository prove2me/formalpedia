-- Prove2me | Theorems.hex_0b.hex_6e.Thm_OfflineStochMatch_Attenuation_poisson_majorization
-- name    : OfflineStochMatch.Attenuation.poisson_majorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:57:42.392167+00:00
-- url     : https://prove2.me/theorems/0b6ec661-5961-5b98-933a-dcfde0d6a962
-- title:
--   $\int_0^Z\Pr[\mathrm{Pois}(2x)<3]\,dx\le\int_0^Z\Pr[\mathrm{Pois}(x(n-1))<n]\,dx$ for $n\ge3$
-- statement:
--   For an integer $n\ge1$ and $x\ge0$, let
--
--   $$P_n(x)=\Pr\big[\mathrm{Pois}(x(n-1))<n\big]=\sum_{k=0}^{n-1}e^{-x(n-1)}\frac{(x(n-1))^k}{k!}$$
--
--   be the probability that a Poisson variable with mean $x(n-1)$ is at most $n-1$. Then for every integer $n\ge3$ and every $Z\in[0,1]$,
--
--   $$\int_0^Z P_3(x)\,dx\;\le\;\int_0^Z P_n(x)\,dx .$$
--
--   So among all patiences $n\ge3$, the Poisson envelope of patience $3$ is the smallest in the cumulative (majorization) order on $[0,1]$. Pointwise comparison fails, since $P_n(1)\to1/2<P_3(1)$. The statement reduces the envelope of every endpoint of patience at least $3$ to the single patience-$3$ envelope $e^{-x(1-y_e)}P_3(x)$ in the lower bound for Theorem 1.
--
--   **Formalization Note** $P_3(x)$ is written as $\sum_{k<3}e^{-2x}(2x)^k/k!$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2.1 p. 13 and §3.2.2 p. 15: the numerical minimization of (12) and (23) over patiences 3 ≤ t ≤ 47 attains its minimum at t = 3; this is the patience-monotonicity of the Poisson envelope behind that observation, in cumulative form

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem poisson_majorization (n : ℕ) (hn : 3 ≤ n) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    ∫ x in (0 : ℝ)..Z, ∑ k ∈ Finset.range 3,
          Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..Z, ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ) := by sorry

end OfflineStochMatch.Attenuation
