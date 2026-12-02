-- Prove2me | Theorems.hex_1f.hex_75.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_drift_inclusion
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_drift_inclusion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:13:11.894101+00:00
-- url     : https://prove2.me/theorems/1f75b95b-6952-5205-9765-176d7521d142
-- title:
--   Prop. 4.1(ii): limit drift lies in the rank-compatible convex hull
-- statement:
--   **The limit drift lies in the rank-compatible convex hull** (deterministic core of the proof of Proposition 4.1(ii)).
--
--   Let $b \in \mathbb R^N$. For $n \in \mathbb N$ let $x^n : [0,\infty) \to \mathbb R^N$ be paths and let $P^n : [0,\infty) \to \mathbb R^N$ be the corresponding rank-driven integrals,
--
--   $$
--   P^n_i(c) - P^n_i(a) = \int_a^c b_{\mathcal R^n_i(u)}\,du, \qquad 0 \le a \le c,\quad \mathcal R^n_i(u) = \operatorname{rank}(i; x^n(u)),
--   $$
--
--   where the integrands are integrable on bounded intervals. Assume that
--
--   1. $x^n \to x$ uniformly on compact time intervals, $\|x^n - x\|^*_t \to 0$ for every $t \ge 0$, where $x$ is continuous on $[0,\infty)$;
--   2. $P^n(t) \to P(t)$ for every $t \ge 0$.
--
--   If $s \ge 0$ and $P$ has right derivative $\beta \in \mathbb R^N$ at $s$, then
--
--   $$
--   \beta \in \operatorname{conv}\{ b_\pi : \pi \in \mathfrak P(x(s)) \},
--   $$
--
--   where $\mathfrak P(y) = \{\pi \in \Pi : y_i < y_j \text{ implies } \pi(i) < \pi(j)\}$ is the set of permutations compatible with the order of the coordinates of $y$ and $b_\pi = (b_{\pi(1)}, \dots, b_{\pi(N)})$.
--
--   This is the pathwise argument in the proof of Proposition 4.1(ii) (the claim (31) and the closing paragraph). Applied along an almost surely convergent version of a subsequence, with $x^n = \hat X^n$ and $P^n = \hat P^{\#,n}$, $b = \lambda_0 p$, it shows that the a.e. derivative $\beta$ of the limit $P$ satisfies the inclusion $\beta(s) \in \operatorname{conv}\{b_\pi : \pi \in \mathfrak P(X(s))\}$ required of a weak solution of (SDIR).
--
--   **Formalization Note** The uniform distance $\|\cdot\|^*_t$ is the mission's `supDist` (in $[0,\infty]$, $\ell^1$ norm), the rank is the mission's `rank` (ties broken by index) and the convex hull is `driftSet`. The right derivative is `HasDerivWithinAt` on $(s, \infty)$, which is implied by differentiability at $s$.
-- source:
--   Atar–Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii), claim (31) and the following paragraph

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem proposition_4_1_ii_drift_inclusion {N : ℕ} (b : Fin N → ℝ) (xn : ℕ → ℝ → Fin N → ℝ) (x : ℝ → Fin N → ℝ)
    (Pn : ℕ → ℝ → Fin N → ℝ) (Pl : ℝ → Fin N → ℝ)
    (hx : ∀ i : Fin N, ContinuousOn (fun t => x t i) (Set.Ici 0))
    (hxn : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => supDist (xn n) x t) atTop (𝓝 0))
    (hint : ∀ n (i : Fin N) (a c : ℝ),
      IntervalIntegrable (fun u => rankDrift b (xn n u) i) volume a c)
    (hPn : ∀ n (a c : ℝ), 0 ≤ a → a ≤ c → ∀ i : Fin N,
      Pn n c i - Pn n a i = ∫ u in a..c, rankDrift b (xn n u) i)
    (hP : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => Pn n t) atTop (𝓝 (Pl t)))
    {s : ℝ} (hs : 0 ≤ s) {β : Fin N → ℝ}
    (hβ : ∀ i : Fin N, HasDerivWithinAt (fun t => Pl t i) (β i) (Set.Ioi s) s) :
    β ∈ driftSet b (x s) := by sorry

end RankBasedSDI.LoadBalancing
