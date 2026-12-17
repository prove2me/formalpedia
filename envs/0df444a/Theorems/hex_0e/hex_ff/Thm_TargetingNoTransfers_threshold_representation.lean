-- Prove2me | Theorems.hex_0e.hex_ff.Thm_TargetingNoTransfers_threshold_representation
-- name    : TargetingNoTransfers.threshold_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:23:49.772146+00:00
-- url     : https://prove2.me/theorems/0eff76eb-6153-5012-af73-f1a11a9ceae3
-- title:
--   Threshold representation of a two-good incentive-compatible rule
-- statement:
--   For two goods, let $x$ be a nonnegative incentive-compatible allocation rule on the simplex. There is a finite positive measure $\nu$ on $[0,1]$ such that, for almost every type under the type density,
--   $$x(\theta)=\int_{[0,1]} x_z(\theta)\,d\nu(z).$$
--
--   This representation converts allocations into positive mixtures of one-dimensional threshold rules.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix D.1, pp. 56–57, forward implication of Fact 6, (34)

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.threshold_representation (P : Primitives 2) (x : Pt 2 → Pt 2) (hx : IsAllocation x) (hi : IsIC x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ z ∂ν, z ∈ Set.Icc 0 1) ∧
      ∀ᵐ θ ∂P.G, ∀ i, x θ i = ∫ z, thresholdRule z θ i ∂ν := by sorry
