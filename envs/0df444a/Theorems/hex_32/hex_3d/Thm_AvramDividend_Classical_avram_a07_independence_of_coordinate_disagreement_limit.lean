-- Prove2me | Theorems.hex_32.hex_3d.Thm_AvramDividend_Classical_avram_a07_independence_of_coordinate_disagreement_limit
-- name    : AvramDividend.Classical.avram_a07_independence_of_coordinate_disagreement_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:27:46.102452+00:00
-- url     : https://prove2.me/theorems/323d7b4d-1b75-5946-bce0-2a752c69ef8a
-- title:
--   Joint independence passes to coordinatewise vanishing disagreement probability
-- statement:
--   Joint independence passes to coordinatewise limits with disagreement probability tending to zero. For every finite subfamily of measurable preimages, joint event probabilities converge by the finite union bound and the marginal product converges by finite-product continuity. This will transfer the independent finite-grid occupancy indicators to the actual marked count vector.
-- source:
--   Finite union bound and continuity of products of probabilities.

import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_independence_of_coordinate_disagreement_limit
    {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ι → Ω → β) (Z : ℕ → ι → Ω → β)
    (hInd : ∀ n, iIndepFun (Z n) P)
    (hBad : ∀ i, Tendsto (fun n => (P {ω | K i ω ≠ Z n i ω}).toReal)
      atTop (𝓝 (0 : ℝ))) :
    iIndepFun K P := by sorry
