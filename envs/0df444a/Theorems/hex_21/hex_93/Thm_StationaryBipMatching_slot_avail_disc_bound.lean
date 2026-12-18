-- Prove2me | Theorems.hex_21.hex_93.Thm_StationaryBipMatching_slot_avail_disc_bound
-- name    : StationaryBipMatching.slot_avail_disc_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:34.304453+00:00
-- url     : https://prove2.me/theorems/219329f8-fe49-5e51-b335-ab22b311c94e
-- title:
--   Availability of the slot chain via the $\mathrm{TOP}$ path (Lemma 3.13 type bound)
-- statement:
--   Fix rates $\lambda_i, \mu_i, \gamma_k > 0$, weights $w_k \ge 0$, kept edges $E$, $L \ge 1$ slots, a step $h > 0$ and a number of steps $N$. Assume
--   $$h\,\nu_i \le 1 \quad\text{and}\quad (N+1)\,h\,\lambda_i \le 2L \qquad \text{for every } i,$$
--   so that all transition probabilities lie in $[0,1]$. Then the expected weighted availability of the slot chain after $N$ steps from the empty configuration satisfies
--   $$\sum_k w_k\,\big(1 - B_k\big) \le \mathbb E\Big[\sum_k w_k\,\mathbf 1[\text{some kept neighbour of } k \text{ is occupied at step } N]\Big],$$
--   where $B_k = \mathtt{slotDiscBound}\ L\ h\ N\ k$.
--
--   Given the $\mathrm{TOP}$ path, the $\mathrm{BOT}$ slots of the neighbours of $k$ are independent two-state chains. Each of them is full at time $N$ with conditional probability at least the discrete analogue of $\lambda_i/2 \int e^{-\int (\mu_i + D_i)}$. Bounding the resulting exponential linearly in the time that the neighbouring $\mathrm{TOP}$ queues are non-empty turns the bound into $\mathrm{TOP}$ one-time and two-time probabilities.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Lemma 3.13 (p. 17) and its proof in Appendix D, inequality (13)-(14) (p. 17)

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Lemma 3.13-type bound for the slot chain: after `N` steps from the empty configuration,
the weighted availability is at least `Σ_j w_j (1 - B_j)` with `B_j = slotDiscBound … j`. -/
theorem slot_avail_disc_bound {m k : ℕ} (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (hw : ∀ j, 0 ≤ w j) (L : ℕ) (hL : 1 ≤ L) (h : ℝ) (hh : 0 < h)
    (N : ℕ) (hnu : ∀ i, h * cmpNu mu gam E i ≤ 1)
    (hp : ∀ i, ((N : ℝ) + 1) * h * lam i ≤ 2 * L) :
    ∑ j, w j * (1 - slotDiscBound lam mu gam E L h N j) ≤
      (slotStep lam mu gam E L h)^[N] (slotAvail w E) (slotEmpty m L) := by sorry

end StationaryBipMatching
