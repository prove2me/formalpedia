-- Prove2me | Theorems.hex_2c.hex_61.Thm_TargetingNoTransfers_threshold_price_bound
-- name    : TargetingNoTransfers.threshold_price_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:49.403485+00:00
-- url     : https://prove2.me/theorems/2c6104f5-08a2-5964-91dd-bd41141ec45b
-- title:
--   Threshold inequalities give a welfare upper bound
-- statement:
--   Suppose a nonnegative price vector covers each single threshold's welfare at its aggregate supply cost:
--   $$w(z)\le c\cdot\varphi(z)\qquad(0\le z\le 1).$$
--   Then every feasible two-good rule has welfare at most $c\cdot s$. This is weak duality for the threshold-measure formulation of Problem 1.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix D.1, pp. 56–58, Fact 6 and the dual of (36)

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.threshold_price_bound (P : Primitives 2) (hP : P.Standing) (c : Pt 2)
    (hc : ∀ i, 0 ≤ c i) (hdual : ∀ z ∈ Set.Icc (0 : ℝ) 1, w2 P z ≤ dot c (phi2 P z)) :
    ∀ x, IsFeasible1 P.G P.s x → objective1 P.G P.lam x ≤ dot c P.s := by sorry
