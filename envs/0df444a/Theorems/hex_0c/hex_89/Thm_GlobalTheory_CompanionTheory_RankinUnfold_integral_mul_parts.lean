-- Prove2me | Theorems.hex_0c.hex_89.Thm_GlobalTheory_CompanionTheory_RankinUnfold_integral_mul_parts
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.integral_mul_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:38.326952+00:00
-- url     : https://prove2.me/theorems/0c8906bc-c295-5c9b-94a3-69ac53f6bb30
-- title:
--   Rankin Unfold: integral mul parts
-- statement:
--   The Rankin Unfold construction uses the integral mul parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L81-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L81-L117

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)

theorem GlobalTheory.CompanionTheory.RankinUnfold.integral_mul_parts (a b : Ω → ℂ) (m : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω)
    (hfin : ∫⁻ ω, ‖a ω‖ₑ * ‖b ω‖ₑ * ENNReal.ofReal (m ω) ∂ρ < ∞) :
    ∫ ω, a ω * b ω * (m ω : ℂ) ∂ρ = ∑ k, ∑ j, uu k * uu j *
      (((∫⁻ ω, ENNReal.ofReal (pp k (a ω)) * ENNReal.ofReal (pp j (b ω)) *
        ENNReal.ofReal (m ω) ∂ρ).toReal : ℝ) : ℂ) := by sorry
