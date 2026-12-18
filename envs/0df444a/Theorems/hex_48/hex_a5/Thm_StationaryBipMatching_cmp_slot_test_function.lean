-- Prove2me | Theorems.hex_48.hex_a5.Thm_StationaryBipMatching_cmp_slot_test_function
-- name    : StationaryBipMatching.cmp_slot_test_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:31.85071+00:00
-- url     : https://prove2.me/theorems/48a5476e-b43b-59d2-a520-79817c5fb7c0
-- title:
--   Slot chains give test functions for the comparison chain
-- statement:
--   Fix rates $\lambda_i, \mu_i, \gamma_k > 0$, weights $w_k \ge 0$, a set $E$ of kept edges, a number $L \ge 1$ of slots, a horizon $S > 0$ and a slack $\eta > 0$.
--
--   For every sufficiently large $N$, consider the slot chain with step $h = S/N$ started from the empty configuration, and let $\mathcal A_N$ be its expected weighted availability after $N$ steps. Then there is a monotone bounded function $W$ on the states of the comparison chain (with one $\mathrm{BOT}$ sub-queue per type) such that, for every state $y$,
--   $$\mathcal A_N - \eta - \sum_k w_k\, \mathbf 1[\text{some kept neighbour queue of } k \text{ is non-empty in } y] \le (\mathcal G W)(y),$$
--   where $\mathcal G$ is the generator of the comparison chain.
--
--   The slot chain removes nodes at least as fast as the comparison chain and is stochastically monotone. Its finite-horizon potential $W = h\sum_{n<N} P^n(\text{availability})$, read through the clamping map, therefore satisfies the generator inequality up to an error of order $h$.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Section 3.3 (Definition 3.9, Claim 3.10) and Appendix D.3.1 (binary queues), D.4 (stochastic dominance)

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- The slot chain yields test functions for the comparison chain: for every number of slots
`L`, horizon `S` and slack `η`, once the step `S/N` is small enough there is a monotone bounded
`W` whose comparison-chain drift dominates the slot chain's availability at time `S` minus the
current availability. -/
theorem cmp_slot_test_function {m k : ℕ} (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (hw : ∀ j, 0 ≤ w j) (L : ℕ) (hL : 1 ≤ L) (S : ℝ) (hS : 0 < S)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (W : CmpState m 0 → ℝ) (C : ℝ), Monotone W ∧
      (∀ y, |W y| ≤ C) ∧ ∀ y,
        (slotStep lam mu gam E L (S / N))^[N] (slotAvail w E) (slotEmpty m L) - η -
          cmpAvail w E y ≤ cmpGen lam mu gam E 0 W y := by sorry

end StationaryBipMatching
