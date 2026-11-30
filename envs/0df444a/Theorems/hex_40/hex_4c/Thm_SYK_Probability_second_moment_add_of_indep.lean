-- Prove2me | Theorems.hex_40.hex_4c.Thm_SYK_Probability_second_moment_add_of_indep
-- name    : SYK.Probability.second_moment_add_of_indep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:44.678494+00:00
-- url     : https://prove2.me/theorems/404c8dc5-8310-53cf-a83f-14ca0c93924d
-- title:
--   Probability: second moment add of indep
-- statement:
--   The second moment of a sum of independent centered variables is additive.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/IndependentMoments.lean#L135-L178
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/IndependentMoments.lean#L135-L178

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability

theorem SYK.Probability.second_moment_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hXY : IndepFun X Y μ)
    (hXmean : (∫ ω, X ω ∂μ) = 0)
    (_hYmean : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := by sorry
