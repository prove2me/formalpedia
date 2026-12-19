-- Prove2me | Theorems.hex_12.hex_e2.Thm_AutobidInapprox_seq_revenue_le_M_welfare_sharp
-- name    : AutobidInapprox.seq_revenue_le_M_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:55:58.456908+00:00
-- url     : https://prove2.me/theorems/12e221ca-afda-5a08-9433-fc1db85e8ac9
-- title:
--   $\mathrm{Rev}\le M\cdot\mathrm{Wel}$ is attained for second-price sequences
-- statement:
--   This theorem shows that the factor $M$ in the bound "revenue is at most $M$ times welfare" for second-price sequences (Definition 4.1) is attained.
--
--   In every round of a second-price sequence a winner pays, per unit, the highest competing bid, which is at most its own bid $m_i v_{ij} \le M v_{ij}$. Averaging over rounds gives
--   $$
--   \mathrm{Rev} \;=\; \frac1T\sum_{t=1}^T\sum_i\sum_j x^{(t)}_{ij}\,p^{(t)}_j \;\le\; M\cdot \frac1T\sum_{t=1}^T\sum_i\sum_j x^{(t)}_{ij}\,v_{ij} \;=\; M\cdot\mathrm{Wel}.
--   $$
--
--   **Statement.** Fix $\beta > 0$, a multiplier cap $M\ge 1$ and a horizon $T \ge 1$. There exist a plain instance (no reserves, no signals) with two autobidders, one item, nonnegative values and multiplier cap $M$, and a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints, such that
--   $$
--   \mathrm{Wel} = \frac{\beta}{M}
--   \qquad\text{and}\qquad
--   \mathrm{Rev} = M \cdot \mathrm{Wel} \;(=\beta).
--   $$
--
--   So, even with RoS constraints imposed up to additive slack $\beta$, the bound $\mathrm{Rev}\le M\cdot\mathrm{Wel}$ cannot be improved. The sequence reaches it by spending exactly the slack $\beta$ on an item that the winner values at only $\beta/M$.
--
--   **Formalization Note** The instance is `Instance (Fin 2) (Fin 1)` with `I.M = M`; welfare and revenue are `seqWelfare` and `seqRevenue`, the averages over rounds $1,\dots,T$, with second-price payments given by `highestOther`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1, Items 1-2 and 4 (pp. 18-19); argument for (18), p. 35

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The factor `M` in `Rev ≤ M · Wel` is attained** (arXiv:2602.09110v1, Definition 4.1,
Items 1-2 and 4, pp. 18-19; cf. the argument for (18), p. 35: a winner pays at most its own bid
`m_i v_{ij} ≤ M v_{ij}`). For every `β > 0`, every `M ≥ 1` and every horizon `T ≥ 1` there is a
plain instance with two autobidders, one item and multiplier cap `M`, and a second-price sequence
satisfying the `β`-approximate time-average RoS constraints, whose average welfare is `β / M` and
whose average revenue is exactly `M` times its average welfare (namely `β`). -/
theorem seq_revenue_le_M_welfare_sharp (β M : ℝ) (hβ : 0 < β) (hM : 1 ≤ M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.M = M ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = β / M ∧ I.seqRevenue T m x = I.M * I.seqWelfare T x := by
  sorry

end AutobidInapprox
