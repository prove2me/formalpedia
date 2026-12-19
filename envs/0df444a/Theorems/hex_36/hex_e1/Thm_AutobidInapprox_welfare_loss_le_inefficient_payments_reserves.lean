-- Prove2me | Theorems.hex_36.hex_e1.Thm_AutobidInapprox_welfare_loss_le_inefficient_payments_reserves
-- name    : AutobidInapprox.welfare_loss_le_inefficient_payments_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:02:19.167866+00:00
-- url     : https://prove2.me/theorems/36e1b7cd-9440-58c4-b8c1-9b6d8e339f18
-- title:
--   With reserves and signals: $\mathrm{OPT}-\mathrm{Wel}\le$ payments on inefficient pairs (any full allocation)
-- statement:
--   This result bounds the welfare loss of any fully allocating outcome by the payments collected on inefficiently allocated pairs, in the presence of reserve prices and signals.
--
--   Consider an instance with nonnegative values, arbitrary item reserve prices and arbitrary bidder-specific signals (Remark 2.2, Definition 3.16). Let $m$ be any multipliers with $m_i\ge1$, and let $x$ be any allocation that sells every item fully ($x_{ij}\ge0$, $\sum_ix_{ij}=1$). The price $p_{ij}$ is the larger of $i$'s effective reserve on $j$ and the highest competing bid $\max_{i'\ne i}m_{i'}v_{i'j}$. Then
--
--   $$
--   \mathrm{OPT}-\mathrm{Wel}(x)\le\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,p_{ij}.
--   $$
--
--   No equilibrium property is needed. When $(m,x)$ is an equilibrium, summing the RoS constraints shows the right-hand side is at most $\mathrm{Rev}(x)\le\mathrm{Wel}(x)$. This gives the price-of-anarchy bound $\mathrm{OPT}\le2\,\mathrm{Wel}$ with reserves under full allocation.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the accounting of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss is bounded by the payments on inefficient pairs, with reserve prices and signals**
(Definition 2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the
accounting of Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). On an instance with
nonnegative values and arbitrary item reserve prices and bidder signals, let `m` be any multipliers
with `m_i ≥ 1` and `x` any allocation that sells every item fully. Then
`OPT - Wel(x) ≤ Σ_{(i,j) : v_{ij} < max_{i'} v_{i'j}} x_{ij} p_{ij}`, where `p_{ij}` is the larger
of the effective reserve and the highest competing bid. -/
theorem welfare_loss_le_inefficient_payments_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : ∀ i j, 0 ≤ x i j) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  sorry

end AutobidInapprox
