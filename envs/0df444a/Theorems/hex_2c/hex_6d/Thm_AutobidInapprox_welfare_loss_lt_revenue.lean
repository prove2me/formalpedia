-- Prove2me | Theorems.hex_2c.hex_6d.Thm_AutobidInapprox_welfare_loss_lt_revenue
-- name    : AutobidInapprox.welfare_loss_lt_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:02:23.494412+00:00
-- url     : https://prove2.me/theorems/2c6d46b9-6b49-545c-b207-1b75837b8948
-- title:
--   Strict loss–revenue inequality: $\mathrm{OPT}-\mathrm{Wel}(x)<\mathrm{Rev}(m,x)$ when revenue is positive
-- statement:
--   Let $I$ be an instance with nonnegative values and no reserve prices, and let $(m,x)$ be an autobidding equilibrium (Definition 2.1) whose revenue is positive. Then
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\;<\;\mathrm{Rev}(m,x).
--   $$
--
--   The chain of inequalities in the proof of Proposition 2.6 (Section A.1) shows that the welfare loss of an equilibrium is at most its revenue. This theorem shows that the inequality is strict whenever any payment is made. Equality is possible only in the degenerate case of zero revenue and zero welfare loss.
--
--   Fix for each item a bidder of highest value, and let $B$ be the welfare collected by the other winners. The refined accounting gives $\mathrm{OPT}-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x)-B$. If $B=0$, all those other winners bid $0$ as top bidders, so their items carry no value, and the equilibrium is optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), displayed chain of inequalities

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare loss is strictly smaller than a positive revenue** (strict form of the chain of
inequalities in the proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26). On an
instance with nonnegative values and no reserve prices, every autobidding equilibrium `(m, x)` with
positive revenue satisfies `sup_{x*} Wel(x*) − Wel(x) < Rev(m, x)`. -/
theorem welfare_loss_lt_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (hrev : 0 < I.revenue m x) :
    I.optAllocWelfare - I.welfare x < I.revenue m x := by
  sorry

end AutobidInapprox
