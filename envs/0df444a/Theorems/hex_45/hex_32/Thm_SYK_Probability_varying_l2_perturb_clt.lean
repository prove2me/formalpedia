-- Prove2me | Theorems.hex_45.hex_32.Thm_SYK_Probability_varying_l2_perturb_clt
-- name    : SYK.Probability.varying_l2_perturb_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:53.732878+00:00
-- url     : https://prove2.me/theorems/45324d03-b248-5748-a488-993fa9159ef8
-- title:
--   Probability: varying l2 perturb clt
-- statement:
--   The Probability construction uses the varying l2 perturb clt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/LpDistributionTransfer.lean#L101-L126
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/LpDistributionTransfer.lean#L101-L126

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.Probability

theorem SYK.Probability.varying_l2_perturb_clt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μs : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μs n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X Y : (n : ℕ) → Ω n → ℝ) (Z : ℝ → ℝ)
    (hX : TendstoInDistribution X atTop Z μs ν)
    (hY : ∀ n, AEMeasurable (Y n) (μs n))
    (R : (n : ℕ) → Lp ℝ 2 (μs n))
    (hR : ∀ n, (R n : Ω n → ℝ) =ᵐ[μs n] fun ω => Y n ω - X n ω)
    (hNorm : Tendsto (fun n => ‖R n‖) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μs ν := by sorry
