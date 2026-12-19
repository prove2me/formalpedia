-- Prove2me | Theorems.hex_3b.hex_dd.Thm_AutobidInapprox_seq_poa_two_minus_inv_cap
-- name    : AutobidInapprox.seq_poa_two_minus_inv_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:27:13.893048+00:00
-- url     : https://prove2.me/theorems/3bdd50dc-9834-56fc-b3e0-9eb9749b444e
-- title:
--   Second-price sequences achieve $\mathrm{OPT}/(2-1/M)$ up to RoS slack
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M$. Let $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ with $T\ge1$ be a sequence of second-price auctions satisfying Items 1–4 of Definition 4.1 with slack $\beta$. Then
--
--   $$
--   M\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-1)\cdot\overline{\mathrm{Wel}}+(M-1)\,|N|\,\beta,
--   \qquad
--   \overline{\mathrm{Wel}}=\frac1T\sum_{t=1}^T\mathrm{Wel}\big(x^{(t)}\big).
--   $$
--
--   Here Definition 4.1 requires the following in every round:
--
--   1. multipliers lie in $[1,M]$;
--   2. each item is charged the second price;
--   3. only highest bidders win, and every item is fully allocated;
--   4. every autobidder $i$ satisfies the time-average RoS constraint $\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}\ge\frac1T\sum_t\sum_jx^{(t)}_{ij}p^{(t)}_j-\beta$.
--
--   For exact sequences ($\beta=0$), the average welfare is at least a $1/(2-1/M)$ fraction of the optimum. This is the sequence analogue of the cap-dependent price-of-anarchy bound for equilibria. It interpolates between the factor $M$, which needs no RoS constraint, and the factor $2$ obtained from the Proposition 2.6 accounting.
--
--   **Formalization Note** No sign condition on $\beta$ is needed. The slack enters only through the time-average RoS constraints, which are summed over the $|N|$ autobidders.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), sequence welfare (p. 19), and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Cap-dependent welfare guarantee for second-price sequences** (Definition 4.1,
arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9). For a sequence of
`T ≥ 1` rounds of second-price auctions with multipliers in `[1, M]` satisfying the `β`-approximate
time-average RoS constraints, on an instance with nonnegative values and at least one autobidder,
`M · sup_{x*} Wel(x*) ≤ (2M − 1) · SeqWel + (M − 1) · |N| · β`. For `β = 0` the average welfare is at
least a `1/(2 − 1/M)` fraction of the optimum. -/
theorem seq_poa_two_minus_inv_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) * (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
