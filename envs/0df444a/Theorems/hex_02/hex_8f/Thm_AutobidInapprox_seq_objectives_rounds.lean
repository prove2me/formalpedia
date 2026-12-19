-- Prove2me | Theorems.hex_02.hex_8f.Thm_AutobidInapprox_seq_objectives_rounds
-- name    : AutobidInapprox.seq_objectives_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:32:10.140594+00:00
-- url     : https://prove2.me/theorems/028f80e6-355a-5987-8e7d-ccacfe14a202
-- title:
--   Sequence welfare and revenue are averages of the per-round objectives
-- statement:
--   Let $I$ be an instance of parallel second-price auctions and $(m^{(t)},x^{(t)})_{t\ge1}$ a sequence of multipliers and allocations, and let $T\in\mathbb N$. The average welfare of the sequence is the average of the per-round welfares:
--
--   $$
--   \mathrm{Wel}=\frac1T\sum_{t=1}^{T}\mathrm{Wel}\big(x^{(t)}\big),\qquad \mathrm{Wel}(x)=\sum_{i,j}x_{ij}v_{ij}.
--   $$
--
--   If moreover the instance has no reserve prices, the average revenue of the sequence is the average of the per-round revenues of Section 2:
--
--   $$
--   \mathrm{Rev}=\frac1T\sum_{t=1}^{T}\mathrm{Rev}\big(m^{(t)},x^{(t)}\big),\qquad \mathrm{Rev}(m,x)=\sum_{i,j}x_{ij}p_{ij}(m).
--   $$
--
--   Here $p_{ij}(m)=\max\{r_{ij},\max_{i'\neq i}m_{i'}v_{i'j}\}$ reduces to the highest competing bid when $r_{ij}=0$. Hence the sequence objectives of Section 4 are time averages of the one-shot objectives of Section 2. In particular, a sequence of equilibria achieves exactly the average of their welfares and revenues.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), objectives of Section 2 (p. 7) and of Section 4 (p. 19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Sequence objectives are averages of per-round objectives** (Definition 4.1 and the
objectives of Section 2, arXiv:2602.09110v1, pp. 7, 19). The average welfare of a sequence is the
average of the per-round welfares `Wel(x^{(t)})`, and, without reserve prices, its average revenue is
the average of the per-round revenues `Rev(m^{(t)}, x^{(t)})` of Section 2. -/
theorem seq_objectives_rounds {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (T : ℕ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.welfare (x t) ∧
      I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.revenue (m t) (x t) := by
  sorry

end AutobidInapprox
