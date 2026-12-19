-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:09.855654+00:00
-- url     : https://prove2.me/submissions/32bded1f-6bf0-4ff7-b3f0-98c3db30aef5

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral

noncomputable section

/-! Operator order and finite sums for the actual positive density integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (T S : HermitianTC H) :
    operator T ≤ operator S ↔ Positive (S - T) := by
  rw [Positive, map_sub, ← nonneg_iff_isPositive, sub_nonneg]
