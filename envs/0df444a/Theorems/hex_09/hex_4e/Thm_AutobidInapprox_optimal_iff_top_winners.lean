-- Prove2me | Theorems.hex_09.hex_4e.Thm_AutobidInapprox_optimal_iff_top_winners
-- name    : AutobidInapprox.optimal_iff_top_winners
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:13:19.582562+00:00
-- url     : https://prove2.me/theorems/094e0c65-c927-599d-b696-7bc2c2dfe3d1
-- title:
--   An allocation is optimal iff only top-value autobidders win
-- statement:
--   Let $I$ be an instance with at least one autobidder, and write $\bar v_j=\max_{i'}v_{i'j}$ for the top value of item $j$. An allocation $x$ ($0\le x_{ij}\le1$, $\sum_ix_{ij}=1$ for every $j$) is welfare-optimal,
--
--   $$
--   \mathrm{Wel}(x)=\sup_{x^*}\mathrm{Wel}(x^*),
--   $$
--
--   if and only if
--
--   $$
--   x_{ij}>0\ \Longrightarrow\ v_{ij}=\bar v_j\qquad\text{for all autobidders }i\text{ and items }j .
--   $$
--
--   In words, an allocation is optimal exactly when every item is shared only among autobidders who value it most. In the paper's analysis, an equilibrium loses welfare only when some autobidder with a higher multiplier outbids the top-value bidder (Proposition 2.6), and the hardness gadgets are designed to force exactly such allocations.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), benchmark sup LWel(x*) of Section 2 (p. 7), accounting in the proof of Proposition 2.6 (Section A.1, p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **An allocation is welfare-optimal iff only top-value autobidders win** (the accounting in the
proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, with the benchmark
`sup_{x*} LWel(x*)` of Section 2, p. 7). On any instance with at least one autobidder, an allocation
`x` attains `Wel(x) = sup_{x*} Wel(x*)` if and only if every autobidder receiving a positive share of
an item values it at the item's top value `max_{i'} v_{i'j}`. -/
theorem optimal_iff_top_winners {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (x : N → S → ℝ) (hx : IsAllocation x) :
    I.welfare x = I.optAllocWelfare ↔
      ∀ i j, 0 < x i j → I.val i j = Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
  sorry

end AutobidInapprox
