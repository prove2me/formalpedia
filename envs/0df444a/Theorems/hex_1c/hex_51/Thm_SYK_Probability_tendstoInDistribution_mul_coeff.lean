-- Prove2me | Theorems.hex_1c.hex_51.Thm_SYK_Probability_tendstoInDistribution_mul_coeff
-- name    : SYK.Probability.tendstoInDistribution_mul_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:46.75713+00:00
-- url     : https://prove2.me/theorems/1c516d42-134b-5297-9c96-c27499c7b837
-- title:
--   Probability: tendsto In Distribution mul coeff
-- statement:
--   Multiplication by a convergent scalar preserves convergence in distribution,
--   including when the source probability space varies with the index.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/DistributionTransfer.lean#L61-L99
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/DistributionTransfer.lean#L61-L99

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology
open SYK SYK.Probability

theorem SYK.Probability.tendstoInDistribution_mul_coeff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μs : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μs n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : (n : ℕ) → Ω n → ℝ) (Z : ℝ → ℝ)
    (hX : TendstoInDistribution X atTop Z μs ν)
    (a : ℕ → ℝ) (b : ℝ) (ha : Tendsto a atTop (𝓝 b)) :
    TendstoInDistribution (fun n ω => a n * X n ω) atTop
      (fun x => b * Z x) μs ν := by sorry
