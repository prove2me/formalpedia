-- Prove2me | Theorems.hex_19.hex_c9.Thm_GlobalTheory_CompanionTheory_RankinUnfold_iter_lintegral
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.iter_lintegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:28.48457+00:00
-- url     : https://prove2.me/theorems/19c9e479-979a-5be1-b3be-af90bf59bf06
-- title:
--   Rankin Unfold: iter lintegral
-- statement:
--   The Rankin Unfold construction uses the iter lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L133-L142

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
variable {K Z A X : Type*} [MeasurableSpace K] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace X] (m₁ : Measure K) (m₂ : Measure Z) (m₃ : Measure A) (m₄ : Measure X)
  [SFinite m₁] [SFinite m₂] [SFinite m₃] [SFinite m₄]

theorem GlobalTheory.CompanionTheory.RankinUnfold.iter_lintegral (E : K × Z × A × X → ℝ≥0∞) (hE : Measurable E) :
    ∫⁻ p, E p ∂(m₁.prod (m₂.prod (m₃.prod m₄))) =
      ∫⁻ κ, ∫⁻ z, ∫⁻ a, ∫⁻ x, E (κ, z, a, x) ∂m₄ ∂m₃ ∂m₂ ∂m₁ := by sorry
