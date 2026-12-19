-- Prove2me | solution 1 for CVQKD.Operator.integrable_rankOne_of_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.105691+00:00
-- url     : https://prove2.me/submissions/59af09ea-68a9-4334-ab71-085a76cbc275

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section

open scoped BigOperators
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
omit [FiniteDimensional ℂ H]

theorem solution {ψ : X → H}
    (hm : AEStronglyMeasurable ψ μ) (hi : Integrable (fun x => ‖ψ x‖ ^ 2) μ) :
    Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ := by
  apply (integrable_norm_iff (aestronglyMeasurable_rankOne hm)).mp
  simpa only [InnerProductSpace.norm_rankOne, ← pow_two] using hi
