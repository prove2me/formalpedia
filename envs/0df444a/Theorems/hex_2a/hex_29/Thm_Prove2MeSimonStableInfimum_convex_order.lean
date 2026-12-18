-- Prove2me | Theorems.hex_2a.hex_29.Thm_Prove2MeSimonStableInfimum_convex_order
-- name    : Prove2MeSimonStableInfimum.convex_order
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:44:06.719485+00:00
-- url     : https://prove2.me/theorems/2a2907a5-fe5d-5f8f-9654-772ff3df685d
-- title:
--   Every permitted pair of indices and every integrable convex test
-- statement:
--   For 1/2≤β<α<1, the normalized infimum at β is below that at α in convex order, with both laws given by the exact source factorization. [Original source](https://arxiv.org/abs/1310.1888v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simon-stable-infimum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simon-stable-infimum/AUDIT.md)
-- source:
--   Thomas Simon, Comparing Fréchet and positive stable laws, Remark 6, journal DOI 10.1214/EJP.v19-3058, https://arxiv.org/abs/1310.1888v2

import Definitions.hex_c4.hex_2c.Def_Prove2MeSimonStableInfimum

open Prove2MeSimonStableInfimum

open scoped BigOperators

theorem Prove2MeSimonStableInfimum.convex_order (β α : ℝ) (_hβ : 1/2 ≤ β) (_hβα : β < α) (_hα : α < 1)
    (μ βLaw : MeasureTheory.Measure ℝ) (_hμ : Stable α μ) (_hβLaw : Stable β βLaw) :
    ConvexOrder (normalized β βLaw) (normalized α μ) := by sorry
