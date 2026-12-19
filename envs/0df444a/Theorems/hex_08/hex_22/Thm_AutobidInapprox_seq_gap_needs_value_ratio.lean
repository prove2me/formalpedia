-- Prove2me | Theorems.hex_08.hex_22.Thm_AutobidInapprox_seq_gap_needs_value_ratio
-- name    : AutobidInapprox.seq_gap_needs_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:30:53.832553+00:00
-- url     : https://prove2.me/theorems/0822071f-b1a9-5b83-959f-81f5d171d284
-- title:
--   Sequences with welfare gap $2-\varepsilon$ need values differing by a factor $1/\varepsilon$
-- statement:
--   Let $I$ be an instance with nonnegative values and at least one autobidder. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), with average welfare $\overline{\mathrm{Wel}}$. Let $0<\varepsilon\le1$, and suppose
--
--   $$
--   (2-\varepsilon)\,\overline{\mathrm{Wel}}+(1-\varepsilon)\,|N|\,\beta\;<\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then some item $j$ has autobidders $i,i'$ with
--
--   $$
--   0\;<\;v_{ij}\;<\;\varepsilon\,v_{i'j}.
--   $$
--
--   Theorem 4.5 shows that it is NP-hard to compute a sequence approximating the optimal one within $2-\varepsilon$. This statement shows that this hardness can only arise on instances where some item is valued by different autobidders at levels that differ by more than a factor $1/\varepsilon$. On instances whose positive values on each item are within a factor $1/\varepsilon$ of each other, every such sequence is a $(2-\varepsilon)$-approximation up to the additive slack $(1-\varepsilon)|N|\beta$, whatever the multipliers.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), Theorem 4.5 (p. 20), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Learning sequences with a welfare gap `2 − ε` need values differing by a factor `1/ε`**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9 and
Section A.1, p. 26, in view of Theorem 4.5, p. 20). Let `T ≥ 1` rounds of second-price auctions
satisfy the `β`-approximate time-average RoS constraints on an instance with nonnegative values and
at least one autobidder, and let `0 < ε ≤ 1`. If
`(2 − ε) · SeqWel + (1 − ε) · |N| · β < sup_{x*} Wel(x*)`, then some item `j` has autobidders
`i, i'` with `0 < v_{ij} < ε · v_{i'j}`. -/
theorem seq_gap_needs_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β <
      I.optAllocWelfare) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < ε * I.val i' j := by
  sorry

end AutobidInapprox
