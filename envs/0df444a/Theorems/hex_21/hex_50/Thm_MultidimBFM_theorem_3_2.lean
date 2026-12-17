-- Prove2me | Theorems.hex_21.hex_50.Thm_MultidimBFM_theorem_3_2
-- name    : MultidimBFM.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:57.863663+00:00
-- url     : https://prove2.me/theorems/21504cd0-288b-5884-aa1a-0e98264eda0c
-- title:
--   Theorem 3.2 — budget-feasible-in-expectation mechanisms: ratio ≥ n/(1+ε) w.r.t. OPT_Alg
-- statement:
--   For every number of items $n\ge1$ and every $\varepsilon>0$ there are players, an additive valuation $v$ and a budget $B>0$ such that every budget-feasible-in-expectation mechanism (on all additive cost functions) obtains expected value at most $\mathrm{OPT}_{Alg}(v,B,c)\cdot\frac{1+\varepsilon}{n}$ on some additive cost profile $c$ with $\mathrm{OPT}_{Alg}(v,B,c)>0$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive cost functions (valid inputs, no no-overbidding) → the mechanism is budget feasible on C = all additive cost functions of each player (additiveCostClass); reason: the proof uses exactly these inputs
--   - reading: "M obtains value at most OPT_Alg(v, B, c)/α for some … c" → additionally 0 < OPT_Alg(v, B, c) at that c; reason: a ratio lower bound: with v ≡ 0 the printed sentence would hold for every mechanism; the proof’s bad inputs have positive optimum
--   - encoding: budget-feasible-in-expectation (randomized) mechanism → LotteryMech with IsBFInExpectation; reason: without loss of generality (conditional expectation of payments given the outcome)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.2, p. 14, PDF 15

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Theorem 3.2** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 3.2, p. 14, PDF 15). Consider any `ε > 0`. There is an
additive valuation `v` and budget `B` such that if `M` is a budget-feasible-in-expectation
mechanism, then `M` obtains value at most `OPT_Alg(v, B, c) · (1 + ε)/n` for some additive cost
function `c`.

**Formalization Note.** For every number of items `n ≥ 1` (`U = Fin n`); players, `v` and `B > 0`
are existential. Randomized mechanisms are lotteries (without loss of generality, see
`Def_MultidimBFM_Mechanism`), budget feasible in expectation on the class of all additive costs.
The bad input has `OPT_Alg(c) > 0` (genuine ratio). -/
theorem theorem_3_2 :
    ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : LotteryMech n k, M.IsBFInExpectation owner (additiveCostClass owner) B →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            M.expValue v c ≤ optAlg owner v B c * ((1 + ε) / n) := by sorry

end MultidimBFM
